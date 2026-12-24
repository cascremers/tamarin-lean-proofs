import Shared.Inputs.IBSProofInputs
import Distribution.Shared.SharedProofCommands

namespace IdBasedProofCommands
open Lean Elab Command

export SharedProofCommands (check)

/-- Recheck the same declarations for a different numbered IBS theory. -/
def inTheory (theoryName file source : String) : CommandElabM Unit :=
  check file (source.replace "BP_IBS_4.Signature" (theoryName ++ ".Signature"))

end IdBasedProofCommands
