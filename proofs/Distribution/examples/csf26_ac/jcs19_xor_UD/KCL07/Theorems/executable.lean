import Distribution.examples.csf26_ac.Shared.SharedResults.Csf26KCL07ExecutableProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.KCL07.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KCL07.deep _root_.KCL07.executable.deep :=
  _root_.KCL07.executable.holds
