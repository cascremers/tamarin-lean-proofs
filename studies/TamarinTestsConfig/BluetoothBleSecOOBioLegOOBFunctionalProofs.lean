import TamarinTestsConfig.BluetoothBleSecOOBioLegOOB
import TamarinTestsConfig.BluetoothFunctionalityProofs

namespace BluetoothLowEnergyPairing_SecOOBioLegOOB

/-- The chosen modes cannot produce the required ResponderFinishedLegPairing event. -/
theorem secOOBio_legOOB_functional_refutation : ¬ secOOBio_legOOB_functional :=
  Bluetooth.Functionality.incompatible deep secOOBio_legOOB_functional.deep
    [ "ResponderFinishedLegPairing",
      "RespExpectKeysize",
      "RespSentRandom",
      "RespSentConfirm",
      "RespDoLegPairing",
      "LegOOBChannel" ]
    rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBioLegOOB
