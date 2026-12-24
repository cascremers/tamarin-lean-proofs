import External.matter_case.case.Variants.LKGT.SigmaKeys
import External.matter_case.case.Variants.LKGT.Signatures

namespace MatterCASE.SigmaCipher
set_option maxHeartbeats 1500000
open Tamarin.Semantics Ephemeral FabricKeys ConstructorOccurrence

private def sym : Pattern := {name := "aead_enc",retainSecond := true,operation := fun f => match f.text with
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

private def applications (t : TheoryTerm) := (encode sym t).fields.filterMap fun
  | .application xs => some xs
  | _ => none

abbrev cipherArgs (t : TheoryTerm) (σ : GSubst FV PV) : List Ephemeral.Q :=
  ((applications t)[0]!).map (fun x => cls (x.inst σ))

abbrev inputI := R[10].premises[1].args[0]
abbrev inputR := R[11].premises[1].args[0]
abbrev outputR := R[9].conclusions[2].args[0]
abbrev outputI := R[10].conclusions[1].args[0]

abbrev publicArgs (σ : GSubst FV PV) := [cls (v σ "x1"),cls (v σ "x2"),cls (v σ "x3"),cls (v σ "x4")]

theorem fields {a b c d k m n l : M}
    (eq : cls (.app "aead_enc" [a,b,c,d]) = cls (.app "aead_enc" [k,m,n,l])) :
    [cls a,cls b,cls c,cls d] = [cls k,cls m,cls n,cls l] := by
  exact application_fields sym _ _ (ok _) eq

private theorem different : cls (.pub "NCASE_Sigma2N".toUTF8) ≠ cls (.pub "NCASE_Sigma3N".toUTF8) :=
  SigmaKeys.differentTag _ _ (by decide)

theorem receivedR {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[11] σ) :
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[10] τ ∧ cipherArgs outputI τ = cipherArgs inputR σ) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j rules[32] τ ∧ publicArgs τ = cipherArgs inputR σ) := by
  classical
  let guard := exactArgs (cipherArgs inputR σ)
  have dirty := dirtyAt (symbol := sym) (σ := σ) (ok guard) network (p := R[11].premises[1]) (t := inputR)
    (List.mem_singleton_self _) (args := (applications inputR)[0]!) (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier sym guard (ok guard) network valid fire _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact False.elim (different (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).2).2).1)
  · exact False.elim (different (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).2).2).1)
  · exact Or.inl ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · exact Or.inr ⟨τ,j,lt,made,arguments_of_hit hit⟩

end MatterCASE.SigmaCipher
