import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.FiringFresh
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace TeslaLosslessShared
open Lean Elab Command

def model : CommandElabM Unit :=
  SharedProofCommands.check "TESLA message algebra" ((include_str "../../Distribution/examples/loops/Shared/TeslaChainModel.lean").replace "TESLA_Scheme2.Auth" "TESLA_Scheme2_lossless.Auth")

/-- The lossless generator stores the current key. Its fresh seed is recovered
by following hash links. Both models use the same allocation lemmas. -/
def allocation : CommandElabM Unit := do
  let src := include_str "../../Distribution/examples/loops/Shared/TeslaChainEpoch.lean"
  let [head,tail] := src.splitOn "structure Epoch" | throwError "expected key epoch"
  let [_,rest] := tail.splitOn "theorem otherAllocation" | throwError "expected fresh allocation"
  let [allocation,_] := rest.splitOn "def Sender" | throwError "expected sender facts"
  SharedProofCommands.check "TESLA allocations" ((head ++ "theorem otherAllocation" ++ allocation ++ "end TESLA_Scheme2.Auth")
    |>.replace "TESLA_Scheme2.Auth" "TESLA_Scheme2_lossless.Auth" |>.replace "R[1]" "R[2]")

end TeslaLosslessShared
