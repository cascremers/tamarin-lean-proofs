import External.lb_rcppa.lbrcppa02.SessionKey

namespace LB_RCPPA.P2_time_period_authorization

theorem proof : LB_RCPPA.P2_time_period_authorization := by
  intro tr adm θ _ ppid _ rsu _ ki _ dp _ i seen
  exact (SessionKey.noSession adm seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P2_time_period_authorization
