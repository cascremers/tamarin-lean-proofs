import Distribution.examples.jcs18.Shared.SharedResults.Dnp3AmoahDYProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_incorrect.deep _root_.DNP3_incorrect.sessionkeys_sourced.deep :=
  _root_.DNP3_incorrect.sessionkeys_sourced.holds
