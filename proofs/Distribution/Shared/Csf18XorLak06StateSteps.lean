import Distribution.Shared.ReplaySteps

elab "#replay_Csf18XorLak06State" : command =>
  ReplaySteps.elaborate (include_str "../examples/csf18_xor/LAK06_state/Csf18XorLak06StateExecutableProofs.lean")
