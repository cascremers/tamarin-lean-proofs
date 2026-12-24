import TamarinDyLean.ProtocolProofs.TaggedMessage
import External.matter_case_accurate_clock.case.FabricSecrecy
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace MatterCASE.SessionKeyOrigin
set_option maxHeartbeats 1500000
open Tamarin.Semantics Ephemeral FabricKeys ConstructorOccurrence

private def network : Exposure.Columns := [("Fabric",[2]),("In",[0]),("K",[0]),("NOsK",[2,3]),("Out",[0])]
private abbrev sites := obligations "kdf" network rules

private theorem ok (g : Guard E) : (model "kdf" g).Respects E := by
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

theorem fromPremise {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {ss salt label : M} (selected : cls (.app "kdf" [ss,salt,label]) ∈ Exposure.select network (p.inst E σ)) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j rules[30] τ ∧ cls (v τ "x1") = cls ss ∧ cls (v τ "x2") = cls salt := by
  classical
  let guard := exactArgs [cls ss,cls salt,cls label]
  have dirty : ¬ Clear guard (ok guard) network (p.inst E σ) := by
    intro clean
    have observed := clean _ selected
    change ((model "kdf" guard).eval (.app "kdf" [ss,salt,label])).2 = _ at observed
    have bit := congrFun observed [false]
    rw [applicationMark] at bit
    change decide ([cls ss,cls salt,cls label] = [cls ss,cls salt,cls label]) = false at bit
    simp at bit
  obtain ⟨ep,he,τ,j,lt,app,hit⟩ := earlier "kdf" guard (ok guard) network valid fire p mem dirty
  change ep ∈ [sites[0]] at he
  obtain rfl := List.mem_singleton.mp he
  have args := List.cons.inj (arguments_of_hit hit)
  exact ⟨τ,j,lt,app,args.1,(List.cons.inj args.2).1⟩

/-- A network observation of a derived key traces back to public application of the KDF. -/
theorem derive {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {ss salt label : M} {t}
    (known : ex.trace.actionOccursAt (row "K" [cls (.app "kdf" [ss,salt,label])]) t) :
    ∃ τ j, Execution.Fired T ex j rules[30] τ ∧ cls (v τ "x2") = cls salt := by
  classical
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(rules[13],rules[13].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have key : cls (v σ "x") = cls (.app "kdf" [ss,salt,label]) := Option.some.inj (col eq 0)
  obtain ⟨τ,j,_,app,_,saltEq⟩ := fromPremise valid fire rules[13].premises[0] (List.getElem_mem ..)
    (ss := ss) (salt := salt) (label := label) (by rw [← key]; exact List.mem_singleton_self _)
  exact ⟨τ,j,app,saltEq⟩

theorem fabricLeak {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Fabric")
    {fid : Ephemeral.Q} {ipk ss tail label : M} (idField : (p.inst E σ).args[0]? = some fid)
    (keyField : (p.inst E σ).args[2]? = some (cls ipk)) {t}
    (known : ex.trace.actionOccursAt (row "K" [cls (.app "kdf" [ss,.app "pair" [ipk,tail],label])]) t) :
    ∃ l, ex.trace.actionOccursAt (row "Leak_IPK" [fid]) l := by
  obtain ⟨ρ,n,registered,id,key⟩ := registration valid fire p mem name idField keyField
  obtain ⟨τ,j,app,salt⟩ := derive valid known
  have paired : cls (.app "pair" [ipk,tail]) = cls (.app "pair" [fresh ρ "ipk",tail]) :=
    Msg.cls_eq_iff.mpr (EqE.cong "pair" [] [tail] (Msg.cls_eq_iff.mp key.symm))
  obtain ⟨k,κ,_,leak,matchId⟩ := FabricSecrecy.beforeKeyDerivation valid registered app (salt.trans paired)
  refine ⟨((k+1 : Nat) : Rat),?_⟩
  rw [← id,← matchId]
  exact (leak.firingAt valid).action R[4].actions[0] (List.getElem_mem ..)

end MatterCASE.SessionKeyOrigin
