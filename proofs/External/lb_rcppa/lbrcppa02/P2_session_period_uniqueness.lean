import External.lb_rcppa.lbrcppa02.Theory
import TamarinDyLean.Replay.Kernel

theorem LB_RCPPA.P2_session_period_uniqueness.proof : LB_RCPPA.P2_session_period_uniqueness := by
  intro tr admissible
  apply admissible.2 LB_RCPPA.session_key_generation.deep
  exact List.getElem_mem (l := LB_RCPPA.deep.restrictions) (n := 7) (by decide)

#tamarin_check_axioms LB_RCPPA.P2_session_period_uniqueness.proof
