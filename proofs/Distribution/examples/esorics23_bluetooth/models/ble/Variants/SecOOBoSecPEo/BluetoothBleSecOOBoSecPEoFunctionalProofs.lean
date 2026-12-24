import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecPEo

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBo_secPEo_functional_refutation : ¬ secOOBo_secPEo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBo_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecPEo
