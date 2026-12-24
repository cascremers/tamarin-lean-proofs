import External.lb_rcppa.lbrcppa02.Registration

namespace LB_RCPPA.P1_ppid_uniqueness_cross
open Tamarin.Semantics GroundExecution Flow Registration

theorem proof : LB_RCPPA.P1_ppid_uniqueness_cross := by
  intro tr adm θ _ r _ v1 _ v2 _ p _ req _ i j ⟨_,two⟩
  exact (noRenewal adm two).elim

#tamarin_check_axioms proof
end LB_RCPPA.P1_ppid_uniqueness_cross
