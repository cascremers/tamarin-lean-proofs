import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBiSecOOBi

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secOOBi_secOOBi_functional_refutation : ¬ secOOBi_secOOBi_functional :=
  Bluetooth.Functionality.incompatible deep secOOBi_secOOBi_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "InitOOBchannel",
      "InitWaitOOBOutput",
      "InitWaitOOBInout" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBiSecOOBi
