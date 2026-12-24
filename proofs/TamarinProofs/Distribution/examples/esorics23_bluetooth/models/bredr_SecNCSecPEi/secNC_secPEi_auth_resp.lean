import Generated.SemanticResults.Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecNCSecPEi.BluetoothBredrSecNCSecPEiAttackProofs

theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.bredr_SecNCSecPEi.secNC_secPEi_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothClassicPairing_SecNCSecPEi.deep _root_.BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_auth_resp.deep :=
  _root_.BluetoothClassicPairing_SecNCSecPEi.secNC_secPEi_auth_resp.fails
