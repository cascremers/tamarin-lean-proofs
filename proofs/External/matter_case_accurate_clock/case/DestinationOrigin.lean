import TamarinDyLean.ProtocolProofs.TaggedMessage
import External.matter_case_accurate_clock.case.FabricKeys
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace MatterCASE.DestinationOrigin
set_option maxHeartbeats 1500000
open Tamarin.Semantics Ephemeral FabricKeys ConstructorOccurrence

private def network : Exposure.Columns := [("Fabric",[2]),("In",[0]),("K",[0]),("NOsK",[2,3]),("Out",[0])]
private abbrev sites := obligations "hmac" network rules

private theorem ok (g : Guard E) : (model "hmac" g).Respects E := by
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

abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev body (σ : GSubst FV PV) (rand : M) := pair rand (pair (v σ "rootPk") (pair (fresh σ "fid") (v σ "rNid")))
abbrev mac (σ : GSubst FV PV) (rand : M) : M := .app "hmac" [v σ "ipk",body σ rand]

private def argsIn (t : TheoryTerm) := (encode "hmac" t).fields.filterMap fun
  | .application xs => some xs
  | _ => none

theorem origin {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[8] σ) :
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[7] τ ∧
      cls (mac τ (fresh τ "iRand")) = cls (mac σ (v σ "iRand")) ∧ cls (v τ "rNid") = cls (v σ "rNid")) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j rules[29] τ ∧ cls (v τ "x1") = cls (v σ "ipk")) := by
  classical
  let guard := exactArgs [cls (v σ "ipk"),cls (body σ (v σ "iRand"))]
  let term := R[8].premises[0].args[0]
  let args := (argsIn term)[0]
  have dirty := dirtyAt (symbol := "hmac") (σ := σ) (ok guard) network (p := R[8].premises[0]) (t := term)
    (List.mem_singleton_self _) (args := args) (by decide +kernel) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier "hmac" guard (ok guard) network valid fire _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have eq := arguments_of_hit hit
    have msg : cls (body τ (fresh τ "iRand")) = cls (body σ (v σ "iRand")) := (List.cons.inj (List.cons.inj eq).2).1
    have parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
      pairClassParts (by decide +kernel) (by decide +kernel) h
    refine Or.inl ⟨τ,j,lt,made,?_,(parts (parts (parts msg).2).2).2⟩
    exact (Msg.cls_app "hmac" [v τ "ipk",body τ (fresh τ "iRand")]).trans
      ((congrArg (MsgE.applySym "hmac") eq).trans (Msg.cls_app "hmac" [v σ "ipk",body σ (v σ "iRand")]).symm)
  · exact Or.inr ⟨τ,j,lt,made,(List.cons.inj (arguments_of_hit hit)).1⟩

end MatterCASE.DestinationOrigin
