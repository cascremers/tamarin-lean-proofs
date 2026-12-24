import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_LegOOBSecPEio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem legOOB_secPEio_functional_refutation : ¬ legOOB_secPEio_functional :=
  Bluetooth.Functionality.incompatible deep legOOB_secPEio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespSecPESendConfirm2",
      "RespSecPEEndPart1",
      "RespSecPESendConfirm1",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_LegOOBSecPEio
