import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofs
import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothConfirmProofs

namespace Bluetooth.Safety
open Tamarin.Semantics Bluetooth.Functionality

/-- Two unequal displays cannot authorize confirmation. Apply the same
missing-action invariant to all remaining rules of the configuration. -/
theorem of_no_confirmation (T : Theory) (missing : List String) (different : NoConfirmation T)
    (closedSet : closedExcept T missing confirmRules = true)
    (L : Lemma) (q : L.traceQuantifier = .allTraces) (h : vacuous missing L.formula = true) :
    Holds FV PV T L := by
  unfold Holds
  rw [q]
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _
  exact sat_of_vacuous (T := T) (possibleExcept closedSet v (different v)) h

end Bluetooth.Safety
