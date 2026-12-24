import Distribution.Shared.ReplaySteps

elab "#replay_IdBasedIBSSimplified" : command =>
  ReplaySteps.elaborate (include_str "../../badIBSmodeling_BPIBS_4_simplified/IdBasedIBSSimplifiedExecutableProofs.lean")
