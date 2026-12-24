import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramRegistration
import TamarinDyLean.ProtocolProofs.ExposureBefore

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def credentials := ["LtkCA","LtkIssuer","ECCPrivKeyCard","Terminal_May_Compromise"]
private def credentialOwner (inst : GroundRuleInstance FV PV E) :=
  inst.conclusions.find? (fun p => credentials.contains p.name) >>= (·.args[0]?)

/-- A credential's fresh allocation fixes the principal named in its state. -/
structure Credential (ex : Exe) (principal key : C) : Prop where
  atom : ∃ n : FV, key = cls (.fresh n)
  creation : ∃ (i : Nat) (within : i < ex.seq.length),
    row "Fr" [key] ∈ ex.seq[i].1.premises ∧ credentialOwner ex.seq[i].1 = some principal

theorem Credential.sameOwner {ex a b k} (valid : Valid ex) (left : Credential ex a k) (right : Credential ex b k) : a = b := by
  obtain ⟨i,hi,fr,la⟩ := left.creation
  obtain ⟨j,hj,other,lb⟩ := right.creation
  obtain rfl := freshUnique valid k hi hj fr other
  exact Option.some.inj (la.symm.trans lb)

private theorem issued {ex i r σ a} (fire : Fire ex i r σ) (v : Var) (fresh : v.sort = .fresh)
    (slot : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (name : credentialOwner (r.inst E σ) = some a) : Credential ex a (cls (σ v)) := by
  have sort := fire.sorted v
  rw [fresh] at sort
  obtain ⟨n,value⟩ := sort
  refine ⟨⟨n,congrArg cls value⟩,i,fire.within,?_,?_⟩
  · rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) slot
  · rw [fire.same]; exact name

theorem caCredential {ex i σ} (f : Fire ex i R[4] σ) : Credential ex (cls (Pub σ "CA")) (cls (F σ "privkCA")) :=
  issued f ⟨"privkCA",.fresh⟩ rfl (List.getElem_mem (l := R[4].premises) (n := 0) (by decide)) rfl

theorem issuerCredential {ex i σ} (f : Fire ex i R[5] σ) : Credential ex (cls (Pub σ "Issuer")) (cls (F σ "privkIssuer")) :=
  issued f ⟨"privkIssuer",.fresh⟩ rfl (List.getElem_mem (l := R[5].premises) (n := 0) (by decide)) rfl

theorem cardCredential {ex i σ} (f : Fire ex i R[13] σ) : Credential ex (cls (F σ "PAN")) (cls (F σ "dC")) :=
  issued f ⟨"dC",.fresh⟩ rfl (List.getElem_mem (l := R[13].premises) (n := 5) (by decide)) rfl

theorem terminalCredential {ex i σ} (f : Fire ex i R[14] σ) : Credential ex (cls (Pub σ "Terminal")) (cls (F σ "dT")) :=
  issued f ⟨"dT",.fresh⟩ rfl (List.getElem_mem (l := R[14].premises) (n := 0) (by decide)) rfl

theorem credentialOfPremise {ex i r σ a k} (valid : Valid ex) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (named : p.name ∈ credentials)
    (args : (p.inst E σ).args = [a,k]) : Credential ex a k := by
  obtain ⟨ep,found,τ,j,_,made,eq⟩ := fire.origin valid p mem
  have rows : ep ∈ credentials.flatMap deep.producers := List.mem_flatMap.mpr ⟨p.name,named,found⟩
  change ep ∈ [(R[4],R[4].conclusions[0]),(R[5],R[5].conclusions[0]),(R[13],R[13].conclusions[1]),(R[14],R[14].conclusions[2])] at rows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
  rcases rows with rfl | rfl | rfl | rfl
  all_goals
    have fields := List.cons.inj ((congrArg Fact.args eq).trans args)
    obtain rfl := fields.1
    obtain rfl := (List.cons.inj fields.2).1
  · exact caCredential made
  · exact issuerCredential made
  · exact cardCredential made
  · exact terminalCredential made


def credentialFields : Columns := [("ECCPrivKeyCard",[0]),
  ("AIP",[1]),
  ("ATC",[0]),
  ("Card_Ready_For_Cryptogram_C8",[1]),
  ("Card_Responded_To_ERRD_C8",[1]),
  ("Card_Responded_To_GPO_C8",[1]),
  ("CertIssuer",[1]),
  ("In",[0]),
  ("K",[0]),
  ("Out",[0]),
  ("Protected_Records",[1]),
  ("Set_Records_C8",[0,1,3]),
  ("Shk",[1]),
  ("Terminal_Ready_For_Cryptogram_C8",[6]),
  ("Terminal_Sent_ERRD_C8",[7]),
  ("Terminal_Sent_ReadRecord_C8",[7]),
  ("Unprotected_Records",[1])]

private def nonCredentialSlot (r : Rule) (v : Var) :=
  v.sort == .fresh && r.premises.contains ⟨"Fr",false,[.var v]⟩ &&
    r.conclusions.all (fun p => !(credentials.contains p.name))

private def disclosureSlots : List (String × Var) :=
  [(R[6].name,⟨"privkCA",.fresh⟩),(R[7].name,⟨"privkIssuer",.fresh⟩),
   (R[9].name,⟨"dC",.fresh⟩),(R[10].name,⟨"dT",.fresh⟩)]

private def clearSlot (r : Rule) (v : Var) := nonCredentialSlot r v || disclosureSlots.contains (r.name,v)

private theorem checkedFields : (allRules ++ [freshRule]).all (checkedUsing credentialFields clearSlot) = true := by decide +kernel

private theorem notAllocated {ex i r σ v principal key} (valid : Valid ex) (owner : Credential ex principal key)
    (fire : Fire ex i r σ) (slot : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (noKey : r.conclusions.all (fun p => !(credentials.contains p.name)) = true) : cls (σ v) ≠ key := by
  rintro rfl
  obtain ⟨j,hj,fr,hasOwner⟩ := owner.creation
  have used : row "Fr" [cls (σ v)] ∈ (ex.seq[i]'fire.within).1.premises := by
    rw [fire.same]; exact List.mem_map_of_mem (f := Fact.inst E σ) slot
  obtain rfl := freshUnique valid (cls (σ v)) fire.within hj used fr
  rw [fire.same] at hasOwner
  have missing : (r.inst E σ).conclusions.find? (fun p => credentials.contains p.name) = none := by
    apply List.find?_eq_none.mpr
    intro q found
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp found
    intro yes
    have rejected := List.all_eq_true.mp noKey p hp
    change credentials.contains p.name = true at yes
    rw [yes] at rejected
    contradiction
  unfold credentialOwner at hasOwner
  rw [missing] at hasOwner
  contradiction

private theorem noDisclosure {ex a b x y} (valid : Valid ex) (owner : Credential ex a x) (quiet : ¬ Seen ex "Compromise" [a])
    (leak : Credential ex b y) (seen : Seen ex "Compromise" [b]) : y ≠ x := by
  rintro rfl
  exact quiet (owner.sameOwner valid leak ▸ seen)

theorem Credential.safePremise {ex principal key} (owner : Credential ex principal key) (valid : Valid ex)
    (quiet : ¬ Seen ex "Compromise" [principal]) {tag : FV} (hTag : key = cls (.fresh tag))
    {i r σ} (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    Safe (respects (E := E) (by decide +kernel) tag) credentialFields (p.inst E σ) := by
  let ok := respects (E := E) (by decide +kernel) tag
  exact safePremiseBefore ok credentialFields clearSlot checkedFields valid (cutoff := i) (by
    intro j s τ _ step member v allow
    simp only [clearSlot,Bool.or_eq_true] at allow
    rcases allow with independent | disclosed
    · simp only [nonCredentialSlot,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at independent
      exact clear_of_separate_fresh (step.firingAt valid) v independent.1.1 tag (fun eq => notAllocated valid owner step independent.1.2 independent.2 (eq.trans hTag.symm))
    · have h := List.contains_iff_mem.mp disclosed
      simp only [disclosureSlots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨nm,rfl⟩ | ⟨nm,rfl⟩ | ⟨nm,rfl⟩ | ⟨nm,rfl⟩
      · have concrete : s ∈ (allRules ++ [freshRule]).filter (·.name == R[6].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr nm⟩
        change s ∈ [R[6]] at concrete
        obtain rfl := List.mem_singleton.mp concrete
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        intro eq
        exact noDisclosure valid owner quiet (credentialOfPremise valid step R[6].premises[0] (.head _) (by decide +kernel) rfl)
          ⟨tick j,(step.firingAt valid).action R[6].actions[0] (.head _)⟩ (eq.trans hTag.symm)
      · have concrete : s ∈ (allRules ++ [freshRule]).filter (·.name == R[7].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr nm⟩
        change s ∈ [R[7]] at concrete
        obtain rfl := List.mem_singleton.mp concrete
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        intro eq
        exact noDisclosure valid owner quiet (credentialOfPremise valid step R[7].premises[0] (.head _) (by decide +kernel) rfl)
          ⟨tick j,(step.firingAt valid).action R[7].actions[0] (.head _)⟩ (eq.trans hTag.symm)
      · have concrete : s ∈ (allRules ++ [freshRule]).filter (·.name == R[9].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr nm⟩
        change s ∈ [R[9]] at concrete
        obtain rfl := List.mem_singleton.mp concrete
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        intro eq
        exact noDisclosure valid owner quiet (credentialOfPremise valid step R[9].premises[0] (.head _) (by decide +kernel) rfl)
          ⟨tick j,(step.firingAt valid).action R[9].actions[0] (.head _)⟩ (eq.trans hTag.symm)
      · have concrete : s ∈ (allRules ++ [freshRule]).filter (·.name == R[10].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr nm⟩
        change s ∈ [R[10]] at concrete
        obtain rfl := List.mem_singleton.mp concrete
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        intro eq
        exact noDisclosure valid owner quiet (credentialOfPremise valid step R[10].premises[0] (.head _) (by decide +kernel) rfl)
          ⟨tick j,(step.firingAt valid).action R[10].actions[0] (.head _)⟩ (eq.trans hTag.symm)) fire (Nat.le_refl _) p mem
/-- A party's certificate-signing or DH private key cannot be supplied in a
knowledge premise while that party remains uncompromised. -/
theorem Credential.hidden {ex principal key} (owner : Credential ex principal key) (valid : Valid ex)
    (quiet : ¬ Seen ex "Compromise" [principal]) {i r σ} (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst E σ).args[0]? = some key) : False := by
  obtain ⟨tag,hTag⟩ := owner.atom
  let ok := respects (E := E) (by decide +kernel) tag
  have safe := owner.safePremise valid quiet hTag fire p mem
  have pick : key ∈ select credentialFields (p.inst E σ) := by
    change _ ∈ ((credentialFields.lookup p.name).getD []).filterMap _
    rw [name,show credentialFields.lookup "K" = some [0] by decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ pick) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
