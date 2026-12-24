import External.securedrop.Executability.SubmissionSeal
import External.securedrop.Executability.CipherOrigins
import TamarinDyLean.ProtocolProofs.AllocationActions

namespace SecureDrop.MessageProtection
open Tamarin.Semantics GroundExecution Exposure CipherFields SubmissionSeal
open SealedExposure (Atom)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Kind where | source | journalist
def Kind.rule : Kind → Rule | .source => R[29] | .journalist => R[36]
def Kind.recipient : Kind → String | .source => "j_eapke_pk" | .journalist => "s_apke_pk"
def Kind.slot : Kind → Nat | .source => 5 | .journalist => 6
private abbrev messageVar : Var := ⟨"msg",.fresh⟩
private theorem freshSlot (k : Kind) : k.rule.premises[k.slot]? = some (Execution.freshSlot messageVar) := by cases k <;> rfl

def columns : Columns := SourceKeys.network ++ [("Passphrase",[1]),("LongTerm_Source_Key",[0,1,2]),
  ("Journalist_Ephemeral_Key_Reveal",[1,2]),("LongTerm_Journalist_APKE_Key",[1]),("LongTerm_Journalist_FETCHING_Key",[1]),
  ("LongTerm_Journalist_SIG_Key",[2]),("LongTerm_Newsroom_Key",[1])]
private def other (k : Kind) (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions k.rule messageVar r v
  | .box .. => false
private def special (k : Kind) := (OpaqueFlow.exceptions SubmissionSeal.ops columns rules).filter (fun (r,a) => !other k r a)
private def publicRecipient (g : GroundRuleInstance FV PV E) := g.actions.findSome? fun a =>
  if a.name == "SourceSubmission" then a.args[3]? else if a.name == "JournalistSubmission" then a.args[4]? else none

private theorem sameRecipient {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Kind) {i j σ τ} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (same : cls (fr σ "msg") = cls (fr τ "msg")) : cls (msg σ k.recipient) = cls (msg τ h.recipient) := by
  have ground := fire.sameAllocation issue valid (by decide +kernel) same
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (freshSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (freshSlot h)))
  have eq := congrArg publicRecipient ground
  cases k <;> cases h <;> exact Option.some.inj eq

private abbrev body (k : Kind) (σ : GSubst FV PV) : M := match k with
  | .source => CipherOrigins.body (CipherOrigins.power (msg σ "s_fetching_sk")) (pk (msg σ "s_pke_sk")) (fr σ "msg")
  | .journalist => pair (lit "submission") (fr σ "msg")

private theorem cleanBody (k : Kind) (σ : GSubst FV PV) (lock tag) (clean : inspect lock tag (fr σ "msg") = clear) :
    inspect lock tag (body k σ) = clear := by
  have pairClear (a b : M) (x : inspect lock tag a = clear) (y : inspect lock tag b = clear) : inspect lock tag (pair a b) = clear := by
    change SealedExposure.visible (SealedExposure.fork _ _) = clear
    rw [SealedExposure.visible_fork,show SealedExposure.visible ((model lock tag).eval a).2 = clear from x,
      show SealedExposure.visible ((model lock tag).eval b).2 = clear from y]
    funext p; cases p with | nil => rfl | cons s p => cases s <;> rfl
  cases k
  · exact pairClear _ _ rfl (pairClear _ _ rfl (pairClear _ _ rfl clean))
  · exact pairClear _ _ rfl clean

private theorem ciphertext {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Kind) {i j σ τ tag} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (val : fr τ "msg" = .fresh tag) (lock : C → Bool) (locked : lock (cls (msg τ h.recipient)) = true)
    (signer info : M) : inspect lock tag (.app "APKE_Enc" [signer,msg σ k.recipient,body k σ,pub σ "NR",info]) = clear := by
  have cleanNR : inspect lock tag (pub σ "NR") = clear := by
    obtain ⟨s,e⟩ := (show ∃ s, pub σ "NR" = .pub s from fire.sorted ⟨"NR",.pub⟩)
    rw [e]; rfl
  obtain ⟨n,raw⟩ := (show ∃ n, fr σ "msg" = .fresh n from fire.sorted messageVar)
  by_cases eq : n = tag
  · exact protectedPayload _ _ _ _ _ (by rw [sameRecipient valid k h fire issue (congrArg cls (raw.trans (eq ▸ val.symm))),locked]) cleanNR
  · apply cleanPayload _ _ _ _ _ (cleanBody k σ lock tag ?_) cleanNR
    rw [raw]
    funext p
    exact decide_eq_false eq


theorem premise {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Kind) {j τ tag} (issue : Execution.Fired T ex j h.rule τ) (val : fr τ "msg" = .fresh tag)
    (lock : C → Bool) (locked : lock (cls (msg τ h.recipient)) = true)
    (noDecrypt : ∀ {i σ}, Execution.Fired T ex i rules[54] σ → lock (cls (pk (msg σ "x2"))) = false)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    OpaqueFlow.Safe (observer lock tag) columns (p.inst E σ) := by
  apply fire.premiseBefore valid (cutoff := i) (OpaqueFlow.Safe (observer lock tag) columns) _ (Nat.le_refl _) p mem
  intro u r ρ _ current member pre
  apply OpaqueFlow.preserves (T := T) (observer lock tag) columns member current.sorted (fun x hx => by cases hx <;> rfl) pre
  intro a ha
  by_cases oth : other h r a = true
  · cases a with
    | box => contradiction
    | «variable» v =>
      have sort : v.sort = .fresh := by
        simp only [other,Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at oth
        exact oth.1.1
      have typed := current.sorted v
      rw [sort] at typed
      obtain ⟨n,raw⟩ := typed
      change inspect lock tag (ρ v) = clear
      rw [raw]
      funext path
      apply decide_eq_false
      rintro rfl
      exact current.otherByActions_ne issue valid (by decide +kernel) (by cases h <;> rfl)
        (freshSlot h) member oth (congrArg cls (raw.trans val.symm))
  · have he : (r,a) ∈ special h := List.mem_filter.mpr ⟨ha,by simp [oth]⟩
    have same : special h = [(special .source)[0],(special .source)[1],(special .source)[2],(special .source)[3],(special .source)[4]] := by
      cases h <;> rfl
    rw [same] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he | he | he | he
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · apply cleanPayload (fr ρ "y") (pk (fr ρ "x")) (msg ρ "pt") (msg ρ "ad") (msg ρ "info")
      · exact (observer lock tag).input columns pre (.variable ⟨"pt",.msg⟩) (by decide +kernel)
      · exact (observer lock tag).input columns pre (.variable ⟨"ad",.msg⟩) (by decide +kernel)
    · exact ciphertext valid .source h current issue val lock locked (msg ρ "s_apke_sk") (CipherOrigins.power (msg ρ "k"))
    · exact ciphertext valid .journalist h current issue val lock locked (fr ρ "j_apke_sk") (msg ρ "s_fetching_pk")
    · apply openClear _ _ (noDecrypt current)
      exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · apply cleanPayload (msg ρ "x1") (msg ρ "x2") (msg ρ "x3") (msg ρ "x4") (msg ρ "x5")
      · exact (observer lock tag).input columns pre (.variable ⟨"x3",.msg⟩) (by decide +kernel)
      · exact (observer lock tag).input columns pre (.variable ⟨"x4",.msg⟩) (by decide +kernel)


/-- Knowing a freshly submitted message requires a decryption using the public
key named by that submission. This holds even with unrestricted mailbox reads. -/
theorem decryption {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Kind) {j τ t} (issue : Execution.Fired T ex j h.rule τ)
    (known : ex.trace.actionOccursAt (row "K" [cls (fr τ "msg")]) t) :
    ∃ i σ, Execution.Fired T ex i rules[54] σ ∧ cls (pk (msg σ "x2")) = cls (msg τ h.recipient) := by
  classical
  apply Classical.byContradiction
  intro absent
  let lock := fun key : C => decide (key = cls (msg τ h.recipient))
  have noDecrypt {i σ} (use : Execution.Fired T ex i rules[54] σ) : lock (cls (pk (msg σ "x2"))) = false :=
    decide_eq_false (fun eq => absent ⟨i,σ,use,eq⟩)
  obtain ⟨tag,value⟩ := (show ∃ n, fr τ "msg" = .fresh n from issue.sorted messageVar)
  obtain ⟨ep,he,ρ,u,seen,_,fields⟩ := Execution.fired_of_action valid known
  change ep ∈ [(rules[42],rules[42].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have pre := premise valid h issue value lock (decide_eq_true rfl) (fun fire => noDecrypt fire) seen rules[42].premises[0] (List.getElem_mem ..)
  have visible := pre _ (List.mem_singleton_self _)
  have same := Option.some.inj (SourceKeys.col fields 0)
  rw [same,value] at visible
  have bit := congrFun visible []
  change decide (tag = tag) = false at bit
  simp at bit

end SecureDrop.MessageProtection
