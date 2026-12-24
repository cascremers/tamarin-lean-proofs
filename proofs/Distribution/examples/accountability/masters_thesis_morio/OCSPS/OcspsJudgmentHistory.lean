import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsClock

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem certificateCong {x y : M} (h : Q x = Q y) : Q (certificate x) = Q (certificate y) := by
  change Msg.cls E (.app "sig" _) = Msg.cls E (.app "sig" _)
  rw [Msg.cls_app,Msg.cls_app]
  simp only [List.map_cons,List.map_nil,unary "pk" (unary "sk" h)]

theorem goodBeforeReveal {ex i σ t q} (ctx : Context ex) (read : Fire ex i (ruleAt 15) σ)
    (good : Q (V σ "status.1") = Q (lit "good")) (revealed : Seen ex "Revealed" [q] t) : ¬ t < tick i := by
  intro before
  obtain ⟨ep,found,τ,u,reveal,rfl,_⟩ := Execution.fired_of_action (T := deep) ctx.valid revealed
  change ep ∈ [(ruleAt 70,act0 70)] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨k,ρ,prior,revoked,_⟩ := LocalStateHistory.earlier 69 70 [] ctx.valid reveal (.head _) (by decide +kernel)
  obtain ⟨h,χ,older,created,carried⟩ := LocalStateHistory.earlier 49 69 [pv "x.2"] ctx.valid revoked (.head _) (by decide +kernel)
  obtain ⟨v,_,write,last⟩ := status ctx read
  rcases write with ⟨m,π,ins,rfl,cert,_⟩|⟨_,_,_,_,_,bad⟩
  · have eq := sameControl 49 49 ctx created ins (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl
    subst m
    have same : Q (P χ "x.2") = Q (P π "x.2") := congrArg (fun g : GroundRuleInstance FV PV E =>
      field 0 (g.premises.getD 0 (row "" []))) (created.same.symm.trans ins.same)
    have ownerEq := (show Q (P χ "x.2") = Q (P ρ "x.2") from carried _ (.head _)).symm.trans same
    have action : Seen ex "Insert" [Q (entry (V σ "cert.1")),Q (lit "revoked")] (tick k) := by
      rw [← pairCong (x := lit "cert_status") rfl ((certificateCong ownerEq).trans cert)]
      exact (revoked.firingAt ctx.valid).action (act0 69) (.head _)
    rcases last (tick k) (lit "revoked") (.pub _) action with early|late
    · exact (Std.not_le_of_gt (tick_lt older)) early
    · exact (Std.not_lt_of_ge (Rat.le_of_lt (Std.lt_trans (tick_lt prior) before))) late
  · exact different (bad.trans good) (some (.inl "revoked".toUTF8)) (some (.inl "good".toUTF8)) rfl rfl (by decide)

end
end OCSPS.Accountability
