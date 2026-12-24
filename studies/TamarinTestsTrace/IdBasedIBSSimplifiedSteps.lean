import TamarinTestsTrace.ReplaySteps

elab "#replay_IdBasedIBSSimplified" : command =>
  ReplaySteps.elaborate (include_str "IdBasedIBSSimplifiedExecutableProofs.lean")
