import External.ssi_reference.ss_theory.Theory
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI
open Tamarin.Semantics

theorem CS39_3_valid_status_check_precedes_revocation.proof : CS39_3_valid_status_check_precedes_revocation := by
  intro tr admissible θ hθ
  have law := admissible.2 ValidCredentialStatusRequiresNoPriorRevocation.deep (List.getElem_mem (l := Reference_SSI.deep.restrictions) (n := 9) (by decide)) θ hθ
  intro a0 ha0 a1 ha1 a2 ha2 a3 a4
  exact law a0 ha0 a1 ha1 a2 ha2 a3 a4

#tamarin_check_axioms CS39_3_valid_status_check_precedes_revocation.proof
end Reference_SSI
