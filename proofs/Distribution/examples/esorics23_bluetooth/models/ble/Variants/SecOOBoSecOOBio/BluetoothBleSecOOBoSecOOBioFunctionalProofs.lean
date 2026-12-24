import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBio.Theory
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothOOBProofs

namespace BluetoothLowEnergyPairing_SecOOBoSecOOBio
open Bluetooth.Channel Tamarin.Semantics

def outOfBand : Flow.Certificate :=
  oob true false true
    [ "InitDoneSecOOBinout_out",
      "InitWaitOOBInout",
      "InitWaitOOBInput",
      "LowEntropy",
      "LowEntropyf4",
      "RespWaitOOBInput",
      "RespWaitOOBOutput" ]

set_option maxHeartbeats 2500000 in
/-- The selected peer cannot supply the out-of-band field required at confirmation. -/
theorem noChannelConfirmation {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired deep ex i r σ)
    (member : r ∈ deep.protocolAndDeductionRules ++ [freshRule]) (name : r.name ∈ outOfBand.blocked) :
    False :=
  impossible deep outOfBand (by bluetooth_channel_equations)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    valid fire member name

/-- Pairing requires the unavailable confirmation. -/
theorem secOOBo_secOOBio_functional_refutation : ¬ secOOBo_secOOBio_functional :=
  incompatibleOOB deep secOOBo_secOOBio_functional.deep outOfBand
    [ "ResponderFinishedSecPairing",
      "RespSecExpectKeysize",
      "RespEndedDHKeyCheck" ]
    noChannelConfirmation rfl (by decide +kernel) (by decide +kernel)

end BluetoothLowEnergyPairing_SecOOBoSecOOBio
