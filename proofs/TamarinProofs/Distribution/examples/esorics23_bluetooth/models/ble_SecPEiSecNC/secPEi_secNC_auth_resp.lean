import Generated.SemanticResults.Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecNC.BluetoothBleSecPEiSecNCAttackProofs

theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEiSecNC.secPEi_secNC_auth_resp.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEiSecNC.deep _root_.BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_auth_resp.deep :=
  _root_.BluetoothLowEnergyPairing_SecPEiSecNC.secPEi_secNC_auth_resp.fails
