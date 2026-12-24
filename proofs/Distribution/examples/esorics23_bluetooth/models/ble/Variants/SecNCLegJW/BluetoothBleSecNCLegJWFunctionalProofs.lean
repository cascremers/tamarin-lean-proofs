import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegJW.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecNCLegJW

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secNC_legJW_functional_refutation : ¬ secNC_legJW_functional :=
  Bluetooth.Functionality.incompatible deep secNC_legJW_functional.deep
    [ "InitiatorFinishedSecPairing",
      "InitSecExpectKeysize",
      "InitEndedDHKeyCheck",
      "InitSendDHKeyCheck",
      "InitEndedStep2",
      "InitUserProceed",
      "RespTriggerUserInteraction" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecNCLegJW
