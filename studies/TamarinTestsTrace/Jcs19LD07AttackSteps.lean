import TamarinTestsTrace.ReplaySteps

elab "#replay_Jcs19LD07Attack" : command =>
  ReplaySteps.elaborate (include_str "Jcs19LD07AttackProofs.lean")
