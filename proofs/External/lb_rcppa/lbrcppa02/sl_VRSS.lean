import External.lb_rcppa.lbrcppa02.Registration

namespace LB_RCPPA.sl_VRSS
open LB_RCPPA.Registration

theorem proof : LB_RCPPA.sl_VRSS := by
  intro tr adm θ _ rta _ vid _ ppid _ req _ i seen
  exact (noRenewal adm seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.sl_VRSS
