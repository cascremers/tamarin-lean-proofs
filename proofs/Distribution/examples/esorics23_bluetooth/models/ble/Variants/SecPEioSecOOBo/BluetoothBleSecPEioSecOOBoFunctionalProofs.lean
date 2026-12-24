import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEioSecOOBo

/-- The chosen modes cannot produce the required InitiatorFinishedSecPairing event. -/
theorem secPEio_secOOBo_functional_refutation : ¬ secPEio_secOOBo_functional :=
  Bluetooth.Functionality.incompatible deep secPEio_secOOBo_functional.deep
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

end BluetoothLowEnergyPairing_SecPEioSecOOBo
