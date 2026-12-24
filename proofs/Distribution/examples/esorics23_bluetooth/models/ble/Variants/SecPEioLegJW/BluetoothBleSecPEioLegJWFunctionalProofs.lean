import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEioLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEio_legJW_functional_refutation : ¬ secPEio_legJW_functional :=
  Bluetooth.Functionality.incompatible deep secPEio_legJW_functional.deep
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

end BluetoothLowEnergyPairing_SecPEioLegJW
