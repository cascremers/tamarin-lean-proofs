import Distribution.Shared.ReplaySteps

/- Instantiate the same trace for each IBS version, rechecking all
derivations with the corresponding signature format and pairing order. -/
elab "#ibs_redirect" : command =>
  ReplaySteps.elaborate (include_str "../../Distribution/examples/idbased/BP_IBS_3/IdBasedIBS3RedirectProofs.lean")
