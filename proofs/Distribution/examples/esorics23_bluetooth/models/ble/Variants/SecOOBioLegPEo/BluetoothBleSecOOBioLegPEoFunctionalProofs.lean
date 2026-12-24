import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioLegPEo.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegPEo

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBio_legPEo_functional_refutation : ¬ secOOBio_legPEo_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legPEo_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "RespUserProceed" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegPEo
