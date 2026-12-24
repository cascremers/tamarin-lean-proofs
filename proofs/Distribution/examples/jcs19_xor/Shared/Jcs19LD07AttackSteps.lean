import Distribution.Shared.ReplaySteps

elab "#replay_Jcs19LD07Attack" : command =>
  ReplaySteps.elaborate (include_str "../LD07/Jcs19LD07AttackProofs.lean")
