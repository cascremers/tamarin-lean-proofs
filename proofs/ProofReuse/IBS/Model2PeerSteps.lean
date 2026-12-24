import Distribution.Shared.ReplaySteps

elab "#ibs_peer" : command =>
  ReplaySteps.elaborate (include_str "../../Distribution/examples/idbased/BP_IBS_2/IdBasedIBS2PeerProofs.lean")
