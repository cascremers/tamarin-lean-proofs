import TamarinTestsTrace.ReplaySteps

elab "#ibs_peer" : command =>
  ReplaySteps.elaborate (include_str "IdBasedIBS2PeerProofs.lean")
