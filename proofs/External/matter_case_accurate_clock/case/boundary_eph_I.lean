import External.matter_case_accurate_clock.case.Ephemeral

namespace MatterCASE.boundary_eph_I
open Tamarin.Semantics

theorem proof : MatterCASE.boundary_eph_I := by
  intro tr adm θ _ node _ pk _ sk _ t seen
  exact Ephemeral.boundaryI adm.1 seen

#tamarin_check_axioms proof
end MatterCASE.boundary_eph_I
