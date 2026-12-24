import External.securedrop.Executability.FetchDH
import External.securedrop.Executability.SigningKeys

namespace SecureDrop.FetchSecrets
open Tamarin.Semantics GroundExecution Exposure CipherFields
open MessageProtection (Kind)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Kind.registration : Kind → Rule | .source => R[22] | .journalist => R[17]
def Kind.secretName : Kind → String | .source => "j_fetching_sk" | .journalist => "passphrase"
def Kind.slotIndex : Kind → Nat | .source => 2 | .journalist => 0
def Kind.field (h : Kind) : Var := ⟨Kind.secretName h,.fresh⟩
def Kind.secret (h : Kind) (m : M) : M := match h with
  | .source => m | .journalist => .app "kdf" [pair (lit "fetch") m]
def Kind.revealEvent : Kind → String | .source => "Reveal_Journalist_Fetching" | .journalist => "Reveal_Source_Fetching"
private abbrev rVar : Var := ⟨"r",.fresh⟩

private def cols (h : Kind) : Columns :=
  (SourceKeys.network.filter (·.1 != "NonPQSecKey")) ++
    [("APKE_MessageSpace",[0]),("Journalist_Ephemeral_Key_Reveal",[1,2]),("LongTerm_Journalist_APKE_Key",[1]),
     ("LongTerm_Journalist_SIG_Key",[2]),("LongTerm_Newsroom_Key",[1])] ++
  (match h with
   | .source => [("LongTerm_Source_Key",[0,1,2]),("Passphrase",[1])]
   | .journalist => [("LongTerm_Source_Key",[1,2]),("LongTerm_Journalist_FETCHING_Key",[1])])

private def other (h : Kind) (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions R[37] rVar r v && Execution.otherByActions (Kind.registration h) (Kind.field h) r v
  | .box .. => false

private def sites (h : Kind) := (OpaqueFlow.exceptions FetchDH.ops (cols h) rules).filter fun (r,a) => !other h r a


structure Data (ex : PrivateKeys.Exe) (h : Kind) where
  startIndex : Nat
  startEnv : GSubst FV PV
  start : Execution.Fired T ex startIndex R[37] startEnv
  random : Nat
  randValue : fr startEnv "r" = .fresh random
  sendIndex : Nat
  sendEnv : GSubst FV PV
  send : Execution.Fired T ex sendIndex h.rule sendEnv
  regIndex : Nat
  regEnv : GSubst FV PV
  reg : Execution.Fired T ex regIndex (Kind.registration h) regEnv
  secret : Nat
  keyValue : regEnv (Kind.field h) = .fresh secret
  recipient : cls (FetchOrigin.peer h sendEnv) = cls (FetchDH.power (Kind.secret h (.fresh secret)))
  shares : cls (FetchDH.power (msg startEnv "k1")) = cls (FetchDH.power (fr sendEnv "x")) ∧
    cls (FetchDH.power (msg startEnv "k2")) = cls (FetchDH.dh (FetchOrigin.peer h sendEnv) (fr sendEnv "x"))

def Data.chosen {ex h} (d : Data ex h) (n : Nat) := decide (n = d.random ∨ n = d.secret)
noncomputable abbrev Data.view {ex h} (d : Data ex h) := FetchDH.view d.chosen
noncomputable abbrev Data.clear {ex h} (d : Data ex h) (c : C) := FetchDH.visible (d.view c) = Exposure.clear

private theorem slotReg (h : Kind) : (Kind.registration h).premises[Kind.slotIndex h]? = some (Execution.freshSlot (Kind.field h)) := by
  cases h <;> rfl

theorem Data.notRandom {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ v} (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (other : Execution.otherByActions R[37] rVar r v = true) :
    cls (σ v) ≠ cls (.fresh d.random) := by
  rw [← d.randValue]
  exact fire.otherByActions_ne d.start valid (by decide +kernel) rfl (slot := 2) rfl member other

theorem Data.notSecret {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ v} (fire : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (other : Execution.otherByActions (Kind.registration h) (Kind.field h) r v = true) : cls (σ v) ≠ cls (.fresh d.secret) := by
  rw [← d.keyValue]
  exact fire.otherByActions_ne d.reg valid (by decide +kernel) (by cases h <;> rfl) (slotReg h) member other

theorem Data.unselected {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ v} (fire : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (a : Execution.otherByActions R[37] rVar r v = true)
    (b : Execution.otherByActions (Kind.registration h) (Kind.field h) r v = true) :
    d.view (cls (σ v)) = DHObservation.atom false := by
  have sort : v.sort = .fresh := by
    simp only [Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at a
    exact a.1.1
  obtain ⟨n,value⟩ := sort ▸ fire.sorted v
  change σ v = .fresh n at value
  have off : d.chosen n = false := by
    apply decide_eq_false
    rintro (eq | eq)
    · exact d.notRandom valid fire member a (congrArg cls (value.trans (congrArg Term.fresh eq)))
    · exact d.notSecret valid fire member b (congrArg cls (value.trans (congrArg Term.fresh eq)))
  rw [value]
  exact congrArg DHObservation.atom off

theorem Data.sendExponent {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules) :
    d.view (cls (fr d.sendEnv "x")) = DHObservation.atom false :=
  d.unselected valid (v := ⟨"x",.fresh⟩) d.send (by cases h; exact List.getElem_mem (l := rules) (n := 29) (by decide); exact List.getElem_mem (l := rules) (n := 36) (by decide)) (by cases h <;> rfl) (by cases h <;> rfl)

theorem Data.recipientView {ex h} (d : Data ex h) :
    d.view (cls (FetchOrigin.peer h d.sendEnv)) = DHObservation.power DHObservation.publicName (DHObservation.atom true) := by
  rw [d.recipient]
  change DHObservation.power DHObservation.publicName _ = _
  apply congrArg (DHObservation.power DHObservation.publicName)
  have yes : d.chosen d.secret = true := decide_eq_true (.inr rfl)
  cases h
  · exact congrArg DHObservation.atom yes
  · change FetchDH.view d.chosen (cls (FetchDH.derive "fetch" (.fresh d.secret))) = DHObservation.atom true
    simpa only [decide_true,Bool.true_and,yes] using FetchDH.derivedAtom d.chosen "fetch" d.secret

theorem Data.protectedKey {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules) :
    ¬ d.clear (cls (ChallengeProtection.challengeKey d.startEnv)) := by
  intro clear
  have bit := ((FetchDH.clear_iff _).mp clear []).2
  change (FetchDH.view d.chosen (cls (.app "kdf" [_])) []).2 0 = false at bit
  rw [FetchDH.kdfView] at bit
  change (d.view (cls (ChallengeProtection.shared d.startEnv)) []).2 0 = false at bit
  have shared : d.view (cls (ChallengeProtection.shared d.startEnv)) = _ := FetchDH.powerView d.chosen _ _
  have twice : d.view (cls (FetchDH.power (msg d.startEnv "k2"))) = _ := congrArg d.view d.shares.2
  change d.view _ = DHObservation.power (d.view (cls (FetchOrigin.peer h d.sendEnv))) (d.view (cls (fr d.sendEnv "x"))) at twice
  have rand : d.view (cls (fr d.startEnv "r")) = DHObservation.atom true := by
    rw [d.randValue]
    exact congrArg DHObservation.atom (show d.chosen d.random = true from decide_eq_true (.inl rfl))
  change d.view (cls (ChallengeProtection.shared d.startEnv)) = DHObservation.power (d.view _) (d.view _) at shared
  rw [twice,d.recipientView,d.sendExponent valid] at shared
  rw [shared,rand] at bit
  contradiction


theorem powerCong {x y : M} (eq : cls x = cls y) : cls (FetchDH.power x) = cls (FetchDH.power y) :=
  Msg.cls_eq_iff.mpr (.cong "exp" [lit "g"] [] (Msg.cls_eq_iff.mp eq))
theorem deriveCong (s : String) {x y : M} (eq : cls x = cls y) : cls (FetchDH.derive s x) = cls (FetchDH.derive s y) :=
  Msg.cls_eq_iff.mpr (.cong "kdf" [] [] (.cong "pair" [lit s] [] (Msg.cls_eq_iff.mp eq)))

abbrev Quiet {ex h} (d : Data ex h) (cutoff : Nat) := ∀ t, t < ((cutoff+1 : Nat) : Rat) →
  ¬ ex.trace.actionOccursAt (row (Kind.revealEvent h) [cls (FetchOrigin.peer h d.sendEnv)]) t

private theorem released {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ n} (reg : Execution.Fired T ex i (Kind.registration h) σ) (raw : σ (Kind.field h) = .fresh n)
    {cutoff t} (quiet : Quiet d cutoff) (before : t < ((cutoff+1 : Nat) : Rat))
    (seen : ex.trace.actionOccursAt (row (Kind.revealEvent h) [cls (FetchDH.power (Kind.secret h (.fresh n)))]) t) : d.chosen n = false := by
  apply decide_eq_false
  rintro (eq | eq)
  · apply d.notRandom valid reg (v := Kind.field h) (by cases h; exact List.getElem_mem (l := rules) (n := 22) (by decide); exact List.getElem_mem (l := rules) (n := 17) (by decide)) (by cases h <;> rfl)
    exact congrArg cls (raw.trans (congrArg Term.fresh eq))
  · apply quiet _ before
    rw [d.recipient,← eq]
    exact seen

private theorem revealJournalist {ex} (d : Data ex .source) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {cutoff} (quiet : Quiet d cutoff) {i σ} (fire : Execution.Fired T ex i R[24] σ) (before : i < cutoff) :
    d.clear (cls (fr σ "j_fetching_sk")) := by
  obtain ⟨ep,he,ν,j,_,reg,eq⟩ := fire.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (fr ν "j_fetching_sk") = cls (fr σ "j_fetching_sk") := Option.some.inj (SourceKeys.col eq 1)
  obtain ⟨n,value⟩ := (show ∃ n, fr ν "j_fetching_sk" = .fresh n from reg.sorted ⟨"j_fetching_sk",.fresh⟩)
  have seen := (fire.firingAt valid).action R[24].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Reveal_Journalist_Fetching" [cls (FetchDH.power (fr σ "j_fetching_sk"))]) _ at seen
  rw [← powerCong same,value] at seen
  have off := released d valid reg value quiet (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) seen
  rw [← same,value]
  apply (FetchDH.clear_iff _).mpr
  change DHObservation.Public (DHObservation.atom (d.chosen n))
  rw [off]
  exact DHObservation.atomPublic

private theorem revealSourcePass {ex} (d : Data ex .journalist) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {cutoff} (quiet : Quiet d cutoff) {i σ} (fire : Execution.Fired T ex i R[18] σ) (before : i < cutoff) :
    d.clear (cls (fr σ "passphrase")) := by
  obtain ⟨ep,he,ν,j,_,reg,eq⟩ := fire.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (fr ν "passphrase") = cls (fr σ "passphrase") := Option.some.inj (SourceKeys.col eq 1)
  obtain ⟨n,value⟩ := (show ∃ n, fr ν "passphrase" = .fresh n from reg.sorted ⟨"passphrase",.fresh⟩)
  have seen := (fire.firingAt valid).action R[18].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Reveal_Source_Fetching" [cls (FetchDH.power (FetchDH.derive "fetch" (fr σ "passphrase")))]) _ at seen
  rw [← powerCong (deriveCong "fetch" same),value] at seen
  have off := released d valid reg value quiet (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) seen
  rw [← same,value]
  apply (FetchDH.clear_iff _).mpr
  change DHObservation.Public (DHObservation.atom (d.chosen n))
  rw [off]
  exact DHObservation.atomPublic

private theorem revealSourceKey {ex} (d : Data ex .journalist) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {cutoff} (quiet : Quiet d cutoff) {i σ} (fire : Execution.Fired T ex i R[19] σ) (before : i < cutoff) :
    d.clear (cls (msg σ "s_fetching_sk")) := by
  obtain ⟨ep,he,ν,j,_,reg,eq⟩ := fire.origin valid R[19].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (FetchDH.derive "fetch" (fr ν "passphrase")) = cls (msg σ "s_fetching_sk") := Option.some.inj (SourceKeys.col eq 0)
  obtain ⟨n,value⟩ := (show ∃ n, fr ν "passphrase" = .fresh n from reg.sorted ⟨"passphrase",.fresh⟩)
  have seen := (fire.firingAt valid).action R[19].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Reveal_Source_Fetching" [cls (FetchDH.power (msg σ "s_fetching_sk"))]) _ at seen
  rw [← powerCong same,value] at seen
  have off := released d valid reg value quiet (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) seen
  rw [← same,value]
  apply (FetchDH.clear_iff _).mpr
  change DHObservation.Public (FetchDH.view d.chosen (cls (FetchDH.derive "fetch" (.fresh n))))
  rw [FetchDH.derivedAtom,off]
  exact DHObservation.atomPublic


private theorem freshShare {ex h} (d : Data ex h) {i r σ} (fire : Execution.Fired T ex i r σ) (v : String) :
    d.clear (cls (FetchDH.power (fr σ v))) := by
  obtain ⟨n,value⟩ := (show ∃ n, fr σ v = .fresh n from fire.sorted ⟨v,.fresh⟩)
  rw [value]
  exact FetchDH.share (b := d.chosen n) rfl

private theorem passShare {ex h} (d : Data ex h) {i σ} (reg : Execution.Fired T ex i R[17] σ) :
    d.clear (cls (FetchDH.power (FetchDH.derive "fetch" (fr σ "passphrase")))) := by
  obtain ⟨n,value⟩ := (show ∃ n, fr σ "passphrase" = .fresh n from reg.sorted ⟨"passphrase",.fresh⟩)
  rw [value]
  exact FetchDH.share (FetchDH.derivedAtom d.chosen "fetch" n)

private theorem sourceShare {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (send : Execution.Fired T ex i R[29] σ) : d.clear (cls (FetchDH.power (msg σ "s_fetching_sk"))) := by
  obtain ⟨ep,he,ν,j,_,reg,eq⟩ := send.origin valid R[29].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (FetchDH.derive "fetch" (fr ν "passphrase")) = cls (msg σ "s_fetching_sk") := Option.some.inj (SourceKeys.col eq 0)
  rw [← powerCong same]
  exact passShare d reg

private theorem rotatingShare {ex h} (d : Data ex h) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[37] σ) (base : d.clear (cls (FetchDH.power (msg σ "k1")))) :
    d.clear (cls (FetchDH.dh (FetchDH.power (msg σ "k1")) (fr σ "r"))) := by
  obtain ⟨n,value⟩ := (show ∃ n, fr σ "r" = .fresh n from fire.sorted rVar)
  by_cases same : n = d.random
  · have ground := fire.sameAllocation d.start valid (by decide +kernel) (congrArg cls (value.trans (same ▸ d.randValue.symm)))
      (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[37].premises) (n := 2) (by decide)))
      (List.mem_map_of_mem (f := Fact.inst E d.startEnv) (List.getElem_mem (l := R[37].premises) (n := 2) (by decide)))
    have args := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind fun f => f.args[0]?) ground
    have equality : cls (FetchDH.dh (FetchDH.power (msg σ "k1")) (fr σ "r")) =
      cls (FetchDH.dh (FetchDH.power (msg d.startEnv "k1")) (fr d.startEnv "r")) := (SourceKeys.parts (Option.some.inj args)).1
    rw [equality]
    apply (FetchDH.clear_iff _).mpr
    change DHObservation.Public (DHObservation.power (d.view (cls (FetchDH.power (msg d.startEnv "k1")))) (d.view (cls (fr d.startEnv "r"))))
    rw [d.shares.1,d.randValue]
    change DHObservation.Public (DHObservation.power (DHObservation.power DHObservation.publicName (d.view (cls (fr d.sendEnv "x")))) (DHObservation.atom (d.chosen d.random)))
    rw [d.sendExponent valid,show d.chosen d.random = true from decide_eq_true (.inl rfl)]
    exact fun _ => ⟨rfl,rfl⟩
  · have off : d.chosen n = false := by
      apply decide_eq_false
      rintro (eq | eq)
      · exact same eq
      · exact d.notSecret valid (v := rVar) fire (List.getElem_mem (l := rules) (n := 37) (by decide)) (by cases h <;> rfl)
          (congrArg cls (value.trans (congrArg Term.fresh eq)))
    apply FetchDH.publicPower base
    rw [value]
    change FetchDH.visible (DHObservation.atom (d.chosen n)) = Exposure.clear
    rw [off]
    rfl


private theorem otherDerivation {ex h} (d : Data ex h) {i σ} (reg : Execution.Fired T ex i R[17] σ) (s : String) (different : s ≠ "fetch") :
    d.clear (cls (FetchDH.derive s (fr σ "passphrase"))) := by
  obtain ⟨n,value⟩ := (show ∃ n, fr σ "passphrase" = .fresh n from reg.sorted ⟨"passphrase",.fresh⟩)
  rw [value]
  change FetchDH.visible (FetchDH.view d.chosen _) = _
  rw [FetchDH.derivedAtom,decide_eq_false different]
  rfl

private theorem fetchDerivation {ex} (d : Data ex .source) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (reg : Execution.Fired T ex i R[17] σ) : d.clear (cls (FetchDH.derive "fetch" (fr σ "passphrase"))) := by
  obtain ⟨n,value⟩ := (show ∃ n, fr σ "passphrase" = .fresh n from reg.sorted ⟨"passphrase",.fresh⟩)
  have independent := d.unselected valid (v := ⟨"passphrase",.fresh⟩) reg (List.getElem_mem (l := rules) (n := 17) (by decide)) rfl rfl
  change d.view (cls (fr σ "passphrase")) = DHObservation.atom false at independent
  rw [value] at independent ⊢
  change FetchDH.visible (FetchDH.view d.chosen _) = _
  rw [FetchDH.derivedAtom]
  change FetchDH.visible (DHObservation.atom (d.chosen n)) = _
  exact congrArg FetchDH.visible independent

private def half (v : String) : SealedExposure.Atom := .box "exp" [.pub "g",.var ⟨v,.msg⟩]

theorem safeBefore {ex h} (d : Data ex h) (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {cutoff} (prePQ : ex.trace.actionOccursAt (row "PrePQAttack" []) ((cutoff+1 : Nat) : Rat)) (quiet : Quiet d cutoff)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    OpaqueFlow.Safe (FetchDH.observer d.chosen) (cols h) (p.inst E σ) := by
  let obs := FetchDH.observer d.chosen
  apply fire.premiseBefore valid (cutoff := cutoff) (OpaqueFlow.Safe obs (cols h)) _ bound p mem
  intro u r ρ before current member pre
  apply OpaqueFlow.preserves (T := T) obs (cols h) member current.sorted (fun x hx => by cases hx <;> rfl) pre
  intro a ha
  by_cases oth : other h r a = true
  · cases a with
    | box => contradiction
    | «variable» v =>
      have ab := Bool.and_eq_true_iff.mp oth
      have off := d.unselected valid current member ab.1 ab.2
      exact congrArg FetchDH.visible off
  have he : (r,a) ∈ sites h := List.mem_filter.mpr ⟨ha,by simp [oth]⟩
  have layout : sites h = (sites h).take 7 ++ (sites .source).drop 7 := by cases h <;> rfl
  rw [layout,List.mem_append] at he
  rcases he with special | common
  · cases h with
    | source =>
      change (r,a) ∈ [(sites .source)[0],(sites .source)[1],(sites .source)[2],(sites .source)[3],(sites .source)[4],(sites .source)[5],(sites .source)[6]] at special
      simp only [List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with eq | eq | eq | eq | eq | eq | eq
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      · exact False.elim (SigningKeys.noPostQuantum adm valid current before prePQ)
      · exact fetchDerivation d valid current
      · exact otherDerivation d current "pke" (by decide)
      · exact otherDerivation d current "apke" (by decide)
      · exact passShare d current
      · exact freshShare d current "j_fetching_sk"
      · exact revealJournalist d valid quiet current before
    | journalist =>
      change (r,a) ∈ [(sites .journalist)[0],(sites .journalist)[1],(sites .journalist)[2],(sites .journalist)[3],(sites .journalist)[4],(sites .journalist)[5],(sites .journalist)[6]] at special
      simp only [List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with eq | eq | eq | eq | eq | eq | eq
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      · exact False.elim (SigningKeys.noPostQuantum adm valid current before prePQ)
      · exact otherDerivation d current "pke" (by decide)
      · exact otherDerivation d current "apke" (by decide)
      · exact passShare d current
      · exact revealSourcePass d valid quiet current before
      · exact revealSourceKey d valid quiet current before
      · exact freshShare d current "j_fetching_sk"
  · change (r,a) ∈ [(sites .source)[7],(sites .source)[8],(sites .source)[9],(sites .source)[10],(sites .source)[11],
        (sites .source)[12],(sites .source)[13],(sites .source)[14],(sites .source)[15],(sites .source)[16]] at common
    simp only [List.mem_cons,List.not_mem_nil,or_false] at common
    rcases common with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    · exact sourceShare d valid current
    · apply FetchDH.publicPower (x := FetchDH.power (msg ρ "k")) (y := fr ρ "x")
      · exact obs.input (cols h) pre (half "k") (by cases h <;> decide +kernel)
      · exact congrArg FetchDH.visible (d.unselected valid (v := ⟨"x",.fresh⟩) current member rfl (by cases h <;> rfl))
    · exact freshShare d current "x"
    · apply FetchDH.publicPower (x := msg ρ "s_fetching_pk") (y := fr ρ "x")
      · exact obs.input (cols h) pre (.variable ⟨"s_fetching_pk",.msg⟩) (by cases h <;> decide +kernel)
      · exact congrArg FetchDH.visible (d.unselected valid (v := ⟨"x",.fresh⟩) current member rfl (by cases h <;> rfl))
    · exact freshShare d current "x"
    · exact rotatingShare d valid current (obs.input (cols h) pre (half "k1") (by cases h <;> decide +kernel))
    · apply FetchDH.publicPower (x := msg ρ "x1") (y := msg ρ "x2")
      · exact obs.input (cols h) pre (.variable ⟨"x1",.msg⟩) (by cases h <;> decide +kernel)
      · exact obs.input (cols h) pre (.variable ⟨"x2",.msg⟩) (by cases h <;> decide +kernel)
    · apply FetchDH.publicMul (x := msg ρ "x1") (y := msg ρ "x2")
      · exact obs.input (cols h) pre (.variable ⟨"x1",.msg⟩) (by cases h <;> decide +kernel)
      · exact obs.input (cols h) pre (.variable ⟨"x2",.msg⟩) (by cases h <;> decide +kernel)
    · exact FetchDH.publicInv (x := msg ρ "x1") (obs.input (cols h) pre (.variable ⟨"x1",.msg⟩) (by cases h <;> decide +kernel))
    · exact FetchDH.publicDigest (x := msg ρ "x1") (obs.input (cols h) pre (.variable ⟨"x1",.msg⟩) (by cases h <;> decide +kernel))

end SecureDrop.FetchSecrets
