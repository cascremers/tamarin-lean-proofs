import TamarinTestsTrace.ReplaySteps

elab "#replay_IdBasedPrintedIBS0" : command =>
  ReplaySteps.elaborate (include_str "IdBasedPrintedIBS0ExecutableProofs.lean")
