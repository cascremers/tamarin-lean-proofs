import Distribution.Shared.ReplaySteps

elab "#replay_IdBasedIBS0" : command =>
  ReplaySteps.elaborate (include_str "../BP_IBS_0/IdBasedIBS0ExecutableProofs.lean")
