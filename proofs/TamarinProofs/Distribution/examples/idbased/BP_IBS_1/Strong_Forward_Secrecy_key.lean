import TamarinSemanticsHolds.TamarinTestsTrace.IdBasedIBS1RedirectProofs

theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_1.Strong_Forward_Secrecy_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1.deep _root_.BP_IBS_1.Strong_Forward_Secrecy_key.deep :=
  _root_.BP_IBS_1.Strong_Forward_Secrecy_key.fails
