import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsGate
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle

namespace Bluetooth.DH.Gate.Ble
open Tamarin.Semantics

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private abbrev reference := BluetoothLowEnergyPairing_SecOOBioSecOOBio.deep

theorem compatible (sel : FV → Bool) : (observer sel).Respects reference.sig.equations := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Bluetooth.DH.Ble.sound sel _ he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first
    | rfl | apply mulAssoc | apply mulComm | apply mulZero | apply mulInv
    | apply powerPower | apply powerZero | apply addAssoc | apply addComm | apply addZero | apply addSelf

abbrev system {T : Theory} (C : Setup T) (eq : ∀ sel, (observer sel).Respects T.sig.equations)
    (direction : Bool) : System T := ⟨C,eq,6,direction⟩

theorem protocol {T : Theory} {ex : Execution FV PV T.sig.equations}
    (C : Setup T) (eq : ∀ sel, (observer sel).Respects T.sig.equations) (direction : Bool)
    {chooseI chooseR actI actR : Rule}
    (rules : T.rules = Bluetooth.DH.Ble.template chooseI chooseR actI actR)
    (ci : keeps (system C eq direction) ex chooseI) (cr : keeps (system C eq direction) ex chooseR)
    (ai : keeps (system C eq direction) ex actI) (ar : keeps (system C eq direction) ex actR) :
    ∀ r ∈ T.rules, keeps (system C eq direction) ex r := by
  intro r hr
  rw [rules] at hr
  simp only [Bluetooth.DH.Ble.template,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · intro _ σ fire _ _
    change True ∧ Public (branch ((observer (selected ex)).eval (σ ⟨"id",.pub⟩)).2
      (branch ((observer (selected ex)).eval (σ ⟨"cap",.pub⟩)).2 zero)) ∧ True
    rw [publicVariable fire "id",publicVariable fire "cap"]
    exact ⟨trivial,publicPair publicZero (publicPair publicZero publicZero),trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact ci
  · exact cr
  · exact fun _ _ _ _ _ => ⟨trivial,publicPair publicZero publicZero,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,publicPair publicZero publicZero,trivial,trivial⟩
  · exact fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ prior _ => False.elim prior.1
  · exact fun _ _ _ prior _ => False.elim prior.1
  · exact ai
  · exact ar
  -- In these two modes neither participant uses the output-only transition.
  · exact fun _ _ _ prior _ => Bool.noConfusion prior.2.1
  · exact fun _ _ fire _ _ => ⟨⟨fun _ => rfl,freshFlag fire "rr"⟩,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.2.1,trivial,trivial⟩
  · exact fun _ _ fire _ pre =>
      ⟨⟨fun h => Bool.noConfusion (h.symm.trans pre.1),freshFlag fire "rr"⟩,trivial⟩
  · intro _ σ fire _ pre
    have pub : Public ((observer (selected ex)).eval (σ ⟨"ni",.fresh⟩)).2 := by
      rw [freshVariable fire "ni"]; exact publicZero
    exact ⟨pre.1,pub,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.1,trivial,pre.1,trivial⟩
  · exact fun _ _ _ prior _ => Bool.noConfusion prior.2.1
  · exact fun _ _ fire _ _ => ⟨⟨fun _ => rfl,freshFlag fire "ri"⟩,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.2.1,trivial,trivial⟩
  · exact fun _ _ fire _ pre =>
      ⟨⟨fun h => Bool.noConfusion (h.symm.trans pre.1),freshFlag fire "ri"⟩,trivial⟩
  · intro _ σ fire _ pre
    have pub : Public ((observer (selected ex)).eval (σ ⟨"nr",.fresh⟩)).2 := by
      rw [freshVariable fire "nr"]; exact publicZero
    exact ⟨trivial,pub,pre.1,trivial,pre.1,trivial⟩
  -- Honest confirmations carry the fresh peer value. The confirmation
  -- required by an input-only participant carries a literal instead.
  · intro _ σ _ _ pre
    exact ⟨pre.1,clearGate ((observer (selected ex)).eval (σ ⟨"dh",.msg⟩)).1 pre.1.2,trivial,trivial⟩
  · intro _ σ _ prior pre
    by_cases h : direction = true
    · exact False.elim (impossible (sel := selected ex) (key := σ ⟨"dh",.msg⟩)
        (prior.1 rfl) (pre.1.1 h) pre.2.1)
    exact ⟨Bool.eq_false_iff.mpr h,trivial,trivial⟩
  · intro _ σ _ prior pre
    by_cases h : direction = false
    · exact False.elim (impossible (sel := selected ex) (key := σ ⟨"dh",.msg⟩)
        (prior.1.1 rfl) (pre.1.1 h) pre.2.1)
    exact ⟨(show direction = true by cases direction <;> first | rfl | contradiction),
      clearGate ((observer (selected ex)).eval (σ ⟨"dh",.msg⟩)).1 pre.1.2,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.1,trivial,publicZero,pre.1,trivial,trivial⟩
  · exact fun _ _ _ _ pre => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ _ pre => ⟨pre.1,trivial,publicZero,pre.1,trivial,trivial⟩
  all_goals exact fun _ _ _ _ _ => ⟨trivial,trivial⟩

end Bluetooth.DH.Gate.Ble
