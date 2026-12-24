import External.lb_rcppa.lbrcppa02.Registration

namespace LB_RCPPA.P1_ppid_uniqueness_reauth
open Tamarin.Semantics GroundExecution Flow Registration

theorem proof : LB_RCPPA.P1_ppid_uniqueness_reauth := by
  intro tr adm θ _ r1 _ r2 _ v1 _ v2 _ p _ req1 _ req2 _ i j ⟨one,_⟩
  exact (noRenewal adm one).elim

#tamarin_check_axioms proof
end LB_RCPPA.P1_ppid_uniqueness_reauth
