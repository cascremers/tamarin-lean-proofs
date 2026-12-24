import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs

/-! Some combinations of modes rule out a required action.
Check the antecedents of each original universal formula for that action.
This proves the implication vacuously, without any assumptions on its conclusion. -/

namespace Bluetooth.Safety
open Tamarin.Semantics Bluetooth.Functionality

/-- Look only under universal binders and on the right of implications.
The entire formula holds if some antecedent requires an impossible action. -/
def vacuous (missing : List String) : Formula → Bool
  | .all _ p => vacuous missing p
  | .imp p q => needsMissing missing p || vacuous missing q
  | _ => false

theorem sat_of_vacuous {T : Theory} {tr : Trace FV PV T.sig.equations} {missing : List String}
    (possible : ∀ {φ : Formula} {θ : Valuation FV PV}, Sat T.sig tr θ φ →
      needsMissing missing φ = false)
    {φ : Formula} {θ : Valuation FV PV} (h : vacuous missing φ = true) :
    Sat T.sig tr θ φ := by
  induction φ generalizing θ with
  | all x p ih =>
    cases x <;> rw [Sat]
    · intro _ _; exact ih h
    · intro _; exact ih h
  | imp p q _ ih =>
    rw [Sat]
    intro hp
    rw [vacuous, possible hp, Bool.false_or] at h
    exact ih h
  | _ => contradiction

theorem of_closed (T : Theory) (missing : List String)
    (closedSet : closed T missing = true) (L : Lemma) (q : L.traceQuantifier = .allTraces)
    (h : vacuous missing L.formula = true) : Holds FV PV T L := by
  unfold Holds
  rw [q]
  rintro tr ⟨⟨ex,v,rfl⟩,_⟩ θ _
  exact sat_of_vacuous (T := T) (possible closedSet v) h

end Bluetooth.Safety
