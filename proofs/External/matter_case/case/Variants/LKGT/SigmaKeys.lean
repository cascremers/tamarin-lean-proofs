import External.matter_case.case.Variants.LKGT.SessionKeyOrigin
import External.matter_case.case.Variants.LKGT.Signatures

namespace MatterCASE.SigmaKeys
set_option maxHeartbeats 1500000
open Tamarin.Semantics Ephemeral FabricKeys ConstructorOccurrence

private def sym : Pattern := {name := "kdf",operation := fun f => match f.text with
  | "aead_enc" => .firstSecond
  | "aead_dec" => .rightSecond
  | _ => Exposure.operation f}
private def network : Exposure.Columns := [("Fabric",[2]),("I_St1",[4]),("In",[0]),("K",[0]),
  ("NOsK",[2,3]),("Out",[0]),("R_St1",[3,4,5])]
private abbrev sites := obligations sym network rules

private theorem ok (g : Guard E) : (model sym g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private def labels (tag : PV) : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun p _ => decide (p = tag),fun f xs => (Exposure.operation f).run xs⟩

private theorem labelsOk (tag : PV) : (labels tag).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

theorem differentTag (a b : PV) (ne : a ≠ b) : cls (.pub a) ≠ cls (.pub b) := by
  intro h
  have bit := congrFun (congrArg ((labels b).onClass (labelsOk _)) h) []
  change decide (a = b) = decide (b = b) at bit
  simp [ne] at bit

private theorem different : cls (.pub "Sigma2".toUTF8) ≠ cls (.pub "Sigma3".toUTF8) :=
  differentTag _ _ (by decide)

private def applications (t : TheoryTerm) := (encode sym t).fields.filterMap fun
  | .application xs => some xs
  | _ => none

abbrev keyArgs (t : TheoryTerm) (σ : GSubst FV PV) : List Ephemeral.Q :=
  ((applications t)[0]!).map (fun x => cls (x.inst σ))

abbrev inputI := R[10].premises[1].args[0]
abbrev inputR := R[11].premises[1].args[0]
abbrev outputR := R[9].conclusions[2].args[0]
abbrev outputI := R[10].conclusions[1].args[0]

abbrev publicArgs (σ : GSubst FV PV) := [cls (v σ "x1"),cls (v σ "x2"),cls (v σ "x3")]

theorem receivedI {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[10] σ) :
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[9] τ ∧ keyArgs outputR τ = keyArgs inputI σ) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j rules[31] τ ∧ publicArgs τ = keyArgs inputI σ) := by
  classical
  let guard := exactArgs (keyArgs inputI σ)
  have dirty := dirtyAt (symbol := sym) (σ := σ) (ok guard) network (p := R[10].premises[1]) (t := inputI)
    (List.mem_singleton_self _) (args := (applications inputI)[0]!) (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier sym guard (ok guard) network valid fire _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · exact Or.inl ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · exact False.elim (different.symm (List.cons.inj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).2).1)
  · exact Or.inr ⟨τ,j,lt,made,arguments_of_hit hit⟩

theorem receivedR {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[11] σ) :
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[10] τ ∧ keyArgs outputI τ = keyArgs inputR σ) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j rules[31] τ ∧ publicArgs τ = keyArgs inputR σ) := by
  classical
  let guard := exactArgs (keyArgs inputR σ)
  have dirty := dirtyAt (symbol := sym) (σ := σ) (ok guard) network (p := R[11].premises[1]) (t := inputR)
    (List.mem_singleton_self _) (args := (applications inputR)[0]!) (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier sym guard (ok guard) network valid fire _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact False.elim (different (List.cons.inj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).2).1)
  · exact False.elim (different (List.cons.inj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).2).1)
  · exact Or.inl ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · exact Or.inr ⟨τ,j,lt,made,arguments_of_hit hit⟩

end MatterCASE.SigmaKeys
