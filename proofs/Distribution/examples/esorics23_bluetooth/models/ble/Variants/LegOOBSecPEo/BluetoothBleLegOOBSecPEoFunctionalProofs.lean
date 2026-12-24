import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBSecPEo

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legOOB_secPEo_functional_refutation : ¬ legOOB_secPEo_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_secPEo_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBSecPEo
