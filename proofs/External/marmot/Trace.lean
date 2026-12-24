import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.GroundExecution
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics GroundExecution

def namedStep (k : Nat) (hk : k < deep.rules.length) (b : Names) : Application deep :=
  protocol deep k hk b.subst (b.sorted sig)

/-- Each scenario starts by allocating its run identifier. Later protocol steps
use that identifier, and this theory has no trace restrictions. -/
theorem admissibleScenario (as : List (Application deep))
    (run : executable [] (fresh deep 0 :: as) = true)
    (tail : as.all (fun b => !(b.rule.premises.isEmpty && b.rule.actions.isEmpty)) = true) :
    deep.IsAdmissibleTrace (actionsTrace (fresh deep 0 :: as)) :=
  ⟨isTrace_singleFresh run tail, fun _ hr => nomatch hr⟩

end distributed_convergence_v0
