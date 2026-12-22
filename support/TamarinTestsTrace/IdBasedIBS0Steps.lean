import TamarinTestsTrace.ReplaySteps

elab "#replay_IdBasedIBS0" : command =>
  ReplaySteps.elaborate (include_str "IdBasedIBS0ExecutableProofs.lean")
