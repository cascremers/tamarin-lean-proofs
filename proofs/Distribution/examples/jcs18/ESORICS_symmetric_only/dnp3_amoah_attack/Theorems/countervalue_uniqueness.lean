import Distribution.examples.jcs18.Shared.SharedResults.Dnp3AmoahProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.countervalue_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_incorrect.deep _root_.DNP3_incorrect.countervalue_uniqueness.deep :=
  _root_.DNP3_incorrect.countervalue_uniqueness.holds
