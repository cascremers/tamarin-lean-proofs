import Distribution.Shared.ReplaySteps

elab "#replay_Jcs19LD07" : command =>
  ReplaySteps.elaborate (include_str "../LD07/Jcs19LD07ExecutableProofs.lean")
