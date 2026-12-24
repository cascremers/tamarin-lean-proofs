import External.imessage_pq3.model.KemSeal
import External.imessage_pq3.model.RatchetDerivation
import TamarinDyLean.ProtocolProofs.AllocationActions

namespace iMessagePQ3.KemProtection
open Tamarin.Semantics GroundExecution Exposure SessionIndex SignatureViews KemSeal
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Encapsulation where | start | ratchet
def Encapsulation.rule : Encapsulation → Rule | .start => R[12] | .ratchet => R[18]
private def slot : Encapsulation → Nat | .start => 6 | .ratchet => 1
private abbrev secretVar : Var := ⟨"kemSS",.fresh⟩
private theorem freshSlot (k : Encapsulation) : k.rule.premises[slot k]? = some (Execution.freshSlot secretVar) := by cases k <;> rfl

def columns : Columns := IdentityKeys.cols.filter (fun x => x.1 != "Session" && x.1 != "RootKey") ++
  [("Session",[8,9,10,12,13,14]),("RootKey",[4])] ++ [("IdentityKey",[1]),("NonPQSecKey",[0])]
private def other (k : Encapsulation) (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions k.rule secretVar r v
  | .box .. => false
private def special (k : Encapsulation) := (OpaqueFlow.exceptions operations columns rules).filter (fun (r,a) => !other k r a)
private def recipient (g : GroundRuleInstance FV PV E) := g.actions.findSome? fun a =>
  if a.name == "SessionSecrets" then a.args[3]? else none

private theorem sameKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Encapsulation) {i j σ τ} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (same : cls (fr σ "kemSS") = cls (fr τ "kemSS")) : cls (msg σ "theirKemPk") = cls (msg τ "theirKemPk") := by
  have ground := fire.sameAllocation issue valid (by decide +kernel) same
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (freshSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (freshSlot h)))
  have eq := congrArg recipient ground
  cases k <;> cases h <;> exact Option.some.inj eq

private theorem ciphertext {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Encapsulation) {i j σ τ tag} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (val : fr τ "kemSS" = .fresh tag) (lock : Q → Bool) (locked : lock (cls (msg τ "theirKemPk")) = true) :
    inspect lock tag (.app "encap" [fr σ "kemSS",msg σ "theirKemPk"]) = clear := by
  obtain ⟨n,raw⟩ := (show ∃ n, fr σ "kemSS" = .fresh n from fire.sorted secretVar)
  by_cases eq : n = tag
  · apply sealedPayload
    rw [sameKey valid k h fire issue (congrArg cls (raw.trans (eq ▸ val.symm))),locked]
  · apply cleanPayload
    rw [raw]
    funext p
    exact decide_eq_false eq

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Encapsulation) {j τ tag} (issue : Execution.Fired T ex j h.rule τ) (val : fr τ "kemSS" = .fresh tag)
    (lock : Q → Bool) (locked : lock (cls (msg τ "theirKemPk")) = true)
    (noDecrypt : ∀ {i σ}, Execution.Fired T ex i rules[47] σ → lock (cls (publicKey (msg σ "x2"))) = false)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    OpaqueFlow.Safe (observer lock tag) columns (p.inst E σ) := by
  apply fire.premiseBefore valid (cutoff := i) (OpaqueFlow.Safe (observer lock tag) columns) _ (Nat.le_refl _) p mem
  intro u r ρ _ current member pre
  apply OpaqueFlow.preserves (T := T) (observer lock tag) columns member current.sorted (fun x hx => natural lock tag x hx) pre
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
    have same : special h = [(special .start)[0],(special .start)[1],(special .start)[2],(special .start)[3],(special .start)[4]] := by
      cases h <;> rfl
    rw [same] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he | he | he | he
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · exact ciphertext valid .start h current issue val lock locked
    · exact ciphertext valid .ratchet h current issue val lock locked
    · apply cleanPayload
      exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · apply (opened _ _ _ _ (noDecrypt current)).trans
      exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · apply defaultClean
      · exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
      · exact (observer lock tag).input columns pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)

/-- Using a fresh encapsulated shared secret requires decapsulation with the
private key corresponding to that encapsulation's recipient. -/
theorem decapsulation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (h : Encapsulation) {j τ}
    (issue : Execution.Fired T ex j h.rule τ) (input : RatchetDerivation.Input ex (cls (fr τ "kemSS"))) :
    ∃ i σ, Execution.Fired T ex i rules[47] σ ∧ cls (publicKey (msg σ "x2")) = cls (msg τ "theirKemPk") := by
  classical
  apply Classical.byContradiction
  intro absent
  let lock := fun key : Q => decide (key = cls (msg τ "theirKemPk"))
  have noDecrypt {i σ} (use : Execution.Fired T ex i rules[47] σ) : lock (cls (publicKey (msg σ "x2"))) = false :=
    decide_eq_false (fun eq => absent ⟨i,σ,use,eq⟩)
  obtain ⟨tag,value⟩ := (show ∃ n, fr τ "kemSS" = .fresh n from issue.sorted secretVar)
  obtain ⟨u,ρ,fire,key⟩ := input
  have pre (p : Fact TheoryTerm) (mem : p ∈ rules[40].premises) :=
    premise valid h issue value lock (decide_eq_true rfl) (fun fire => noDecrypt fire) fire p mem
  have clean : (observer lock tag).view (cls (fr τ "kemSS")) = clear := by
    rcases key with k | k <;> rw [← k]
    · exact pre rules[40].premises[0] (List.getElem_mem ..) _ (List.mem_singleton_self _)
    · exact pre rules[40].premises[1] (List.getElem_mem ..) _ (List.mem_singleton_self _)
  rw [value] at clean
  have bit := congrFun clean []
  change decide (tag = tag) = false at bit
  simp at bit

end iMessagePQ3.KemProtection
