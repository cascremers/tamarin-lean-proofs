import TamarinTestsTrace.ReplaySteps

elab "#replay_Csf18XorLak06State" : command =>
  ReplaySteps.elaborate (include_str "Csf18XorLak06StateExecutableProofs.lean")
