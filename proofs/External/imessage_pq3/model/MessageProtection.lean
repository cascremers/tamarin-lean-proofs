import External.imessage_pq3.model.MessageSeal
import TamarinDyLean.ProtocolProofs.AllocationActions

namespace iMessagePQ3.MessageProtection
open Tamarin.Semantics GroundExecution Exposure SessionIndex SignatureViews SignedPackets MessageSeal
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def slot : Send → Nat | .start => 4 | .symmetric => 1 | .withKem => 2 | .withoutKem => 1
private abbrev messageVar : Var := ⟨"msg",.fresh⟩
private theorem freshSlot (k : Send) : k.rule.premises[slot k]? = some (Execution.freshSlot messageVar) := by cases k <;> rfl

def columns : Columns := IdentityKeys.cols ++ [("IdentityKey",[1]),("NonPQSecKey",[0])]
private def other (k : Send) (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions k.rule messageVar r v
  | .box .. => false
private def special (k : Send) := (OpaqueFlow.exceptions operations columns rules).filter (fun (r,a) => !other k r a)
private def messageKey (g : GroundRuleInstance FV PV E) := g.actions.findSome? fun a =>
  if a.name == "SessionSecrets" then a.args[6]? else none

private theorem sameKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Send) {i j σ τ} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (same : cls (fr σ "msg") = cls (fr τ "msg")) : cls (k.key.inst σ) = cls (h.key.inst τ) := by
  have ground := fire.sameAllocation issue valid (by decide +kernel) same
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (freshSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (freshSlot h)))
  have eq := congrArg messageKey ground
  cases k <;> cases h <;> exact Option.some.inj eq

private theorem ciphertext {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Send) {i j σ τ tag} (fire : Execution.Fired T ex i k.rule σ) (issue : Execution.Fired T ex j h.rule τ)
    (val : fr τ "msg" = .fresh tag) (lock : Q → Bool) (locked : lock (cls (h.key.inst τ)) = true) :
    inspect lock tag (.app "senc" [fr σ "msg",k.key.inst σ]) = clear := by
  obtain ⟨n,raw⟩ := (show ∃ n, fr σ "msg" = .fresh n from fire.sorted messageVar)
  by_cases eq : n = tag
  · apply sealedPayload
    rw [sameKey valid k h fire issue (congrArg cls (raw.trans (eq ▸ val.symm))),locked]
  · apply cleanPayload
    rw [raw]
    funext p
    exact decide_eq_false eq

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Send) {j τ tag} (issue : Execution.Fired T ex j h.rule τ) (val : fr τ "msg" = .fresh tag)
    (lock : Q → Bool) (locked : lock (cls (h.key.inst τ)) = true)
    (noDecrypt : ∀ {i σ}, Execution.Fired T ex i rules[34] σ → lock (cls (msg σ "x2")) = false)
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
    have same : special h = [(special .start)[0],(special .start)[1],(special .start)[2],(special .start)[3],(special .start)[4],(special .start)[5],(special .start)[6]] := by
      cases h <;> rfl
    rw [same] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he | he | he | he | he | he
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    · exact ciphertext valid .start h current issue val lock locked
    · exact ciphertext valid .symmetric h current issue val lock locked
    · exact ciphertext valid .withKem h current issue val lock locked
    · exact ciphertext valid .withoutKem h current issue val lock locked
    · apply cleanPayload
      exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · apply (opened _ _ _ _ (noDecrypt current)).trans
      exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    · apply defaultClean
      · exact (observer lock tag).input columns pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
      · exact (observer lock tag).input columns pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)

/-- A known message allocated by a send requires decryption under that send's message key. -/
theorem decryption {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Send) {j τ t} (issue : Execution.Fired T ex j h.rule τ)
    (known : ex.trace.actionOccursAt (row "K" [cls (fr τ "msg")]) t) :
    ∃ i σ, Execution.Fired T ex i rules[34] σ ∧ cls (msg σ "x2") = cls (h.key.inst τ) := by
  classical
  apply Classical.byContradiction
  intro absent
  let lock := fun key : Q => decide (key = cls (h.key.inst τ))
  have noDecrypt {i σ} (use : Execution.Fired T ex i rules[34] σ) : lock (cls (msg σ "x2")) = false :=
    decide_eq_false (fun eq => absent ⟨i,σ,use,eq⟩)
  obtain ⟨tag,value⟩ := (show ∃ n, fr τ "msg" = .fresh n from issue.sorted messageVar)
  obtain ⟨ep,he,ρ,u,seen,_,fields⟩ := Execution.fired_of_action valid known
  change ep ∈ [(rules[23],rules[23].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have pre := premise valid h issue value lock (decide_eq_true rfl) (fun fire => noDecrypt fire) seen rules[23].premises[0] (List.getElem_mem ..)
  have visible := pre _ (List.mem_singleton_self _)
  have same := Option.some.inj (field fields 0)
  rw [same,value] at visible
  have bit := congrFun visible []
  change decide (tag = tag) = false at bit
  simp at bit

end iMessagePQ3.MessageProtection
