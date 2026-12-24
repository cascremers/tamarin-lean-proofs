import Distribution.Shared.ReplaySteps

elab "#ibs_peer" : command =>
  ReplaySteps.elaborate (include_str "../../BP_IBS_2/IdBasedIBS2PeerProofs.lean")
