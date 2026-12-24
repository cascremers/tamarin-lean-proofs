import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEiSecJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEi_secJW_functional_refutation : ¬ secPEi_secJW_functional :=
  Bluetooth.Functionality.incompatible deep secPEi_secJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitSecPESendRandom2",
      "InitSecPESendConfirm2",
      "InitSecPEEndPart1",
      "InitSecPESendRandom1",
      "InitSecPESendConfirm1",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEiSecJW
