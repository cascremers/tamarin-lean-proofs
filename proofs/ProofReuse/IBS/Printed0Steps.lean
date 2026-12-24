import Distribution.Shared.ReplaySteps

elab "#replay_IdBasedPrintedIBS0" : command =>
  ReplaySteps.elaborate (include_str "../../Distribution/examples/idbased/proofs/BP_IBS_0_full_without_secrecy/IdBasedPrintedIBS0ExecutableProofs.lean")
