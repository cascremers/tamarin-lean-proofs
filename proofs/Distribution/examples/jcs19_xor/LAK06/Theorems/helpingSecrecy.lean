import Distribution.examples.csf18_xor.LAK06.SharedResults.XorLAK06Proofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs19_xor.LAK06.helpingSecrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.helpingSecrecy.deep :=
  _root_.LAK06.helpingSecrecy.holds
