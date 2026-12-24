import Distribution.Shared.ReplaySteps

elab "#replay_IdBasedIBSSimplified" : command =>
  ReplaySteps.elaborate (include_str "../../Distribution/examples/idbased/badIBSmodeling_BPIBS_4_simplified/IdBasedIBSSimplifiedExecutableProofs.lean")
