import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsResponseOrigin

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem readAtVerdict {ex i σ} (revoked : Bool) (ctx : Context ex) (fire : Fire ex i (ruleAt (verdictNo revoked)) σ) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt 15) τ ∧ Q (V τ "cert.1") = Q (V σ "cert.2") ∧
      Q (V τ "status.1") = Q (lit (result revoked)) ∧ Q (F τ "t.1") = Q (F σ "t.2") := by
  obtain ⟨u,ρ,prior,report,cert,stat,time⟩ := judgedReport revoked ctx fire
  obtain ⟨j,τ,lt,reader,carried⟩ := LocalStateHistory.earlier 15 17 [mv "cert.1",mv "status.1",fv "t.1"] ctx.valid report
    (.head _) (by decide +kernel)
  exact ⟨j,τ,by omega,reader,(carried _ (.head _)).trans cert,(carried _ (.tail _ (.head _))).trans stat,
    (carried _ (.tail _ (.tail _ (.head _)))).trans time⟩

theorem revocation {ex j τ} (ctx : Context ex) (fire : Fire ex j (ruleAt 15) τ)
    (revoked : Q (V τ "status.1") = Q (lit "revoked")) :
    ∃ u ρ, tick u < tick j ∧ Fire ex u (ruleAt 69) ρ ∧ Q (certificate (P ρ "x.2")) = Q (V τ "cert.1") := by
  obtain ⟨t,lt,write,_⟩ := status ctx fire
  rcases write with ⟨_,_,_,_,_,good⟩|⟨u,ρ,made,rfl,cert,_⟩
  · exact (different (good.trans revoked) (some (.inl "good".toUTF8)) (some (.inl "revoked".toUTF8)) rfl rfl (by decide)).elim
  · exact ⟨u,ρ,lt,made,cert⟩

theorem corruptOfBlame {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 39) σ) : Corrupted ex (Q (ident (extract (V σ "cert.2")))) := by
  obtain ⟨j,τ,_,read,cert,stat,_⟩ := readAtVerdict true ctx fire
  obtain ⟨u,ρ,_,insert,key⟩ := revocation ctx read stat
  obtain ⟨h,χ,_,bad,eq⟩ := LocalStateHistory.earlier 67 69 [pv "x.2"] ctx.valid insert (.head _) (by decide +kernel)
  have who : Q (P χ "x.2") = Q (ident (extract (V σ "cert.2"))) :=
    (eq _ (.head _)).trans ((certOwner _).symm.trans (unary "id" (unary "extract" (key.trans cert))))
  refine ⟨tick h,?_⟩
  rw [← who]
  exact (bad.firingAt ctx.valid).action (act0 67) (.head _)

end
end OCSPS.Accountability
