import TamarinTestsTrace.ReplaySteps

/- Recheck the IBS0 initiator witness on both IBS1 presentations. -/
elab "#ibs1_initiator" : command =>
  ReplaySteps.elaborate ((include_str "IdBasedIBS0InitiatorProofs.lean").replace "BP_IBS_0." "")
