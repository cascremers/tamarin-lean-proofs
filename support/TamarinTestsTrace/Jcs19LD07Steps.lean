import TamarinTestsTrace.ReplaySteps

elab "#replay_Jcs19LD07" : command =>
  ReplaySteps.elaborate (include_str "Jcs19LD07ExecutableProofs.lean")
