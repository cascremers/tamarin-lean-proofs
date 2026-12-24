import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEiSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecPEiSecOOBio

/-- The chosen modes cannot produce the required ResponderFinishedSecPairing event. -/
theorem secPEi_secOOBio_functional_refutation : ¬ secPEi_secOOBio_functional :=
  Bluetooth.Functionality.incompatible deep secPEi_secOOBio_functional.deep
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck",
      "RespEndedStep2",
      "RespDoneSecOOBexchange",
      "RespWaitOOBOutput",
      "RespWaitOOBInput",
      "InitOOBchannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecPEiSecOOBio
