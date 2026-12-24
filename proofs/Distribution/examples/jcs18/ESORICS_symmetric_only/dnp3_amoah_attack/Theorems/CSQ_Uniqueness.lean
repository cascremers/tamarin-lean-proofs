import Distribution.examples.jcs18.Shared.SharedResults.BeyondDnp3AmoahCSQProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_amoah_attack.CSQ_Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3_incorrect.deep _root_.DNP3_incorrect.CSQ_Uniqueness.deep :=
  _root_.DNP3_incorrect.CSQ_Uniqueness.holds
