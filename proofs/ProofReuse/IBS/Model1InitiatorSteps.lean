import Distribution.Shared.ReplaySteps

/- Recheck the IBS0 initiator witness on both IBS1 presentations. -/
elab "#ibs1_initiator" : command =>
  ReplaySteps.elaborate ((include_str "../../Distribution/examples/idbased/BP_IBS_0/IdBasedIBS0InitiatorProofs.lean").replace "BP_IBS_0." "")
