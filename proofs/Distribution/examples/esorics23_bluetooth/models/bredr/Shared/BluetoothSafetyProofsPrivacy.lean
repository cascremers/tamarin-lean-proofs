import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsStages
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsSenderBredr

namespace Bluetooth.Contents
open Tamarin.Semantics Bluetooth.DH
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {s : Reading} {ex : Ex}

structure Privacy (s : Reading) (ex : Ex) : Prop where
  safe : SafeInputs s ex
  secretI : ∀ {i σ}, Fire s ex i (rf 30) σ → Secret (observed ex (sub σ "dh"))
  secretR : ∀ {i σ}, Fire s ex i (rf 31) σ → Secret (left (observed ex (cls (keyR σ))))

/-- In particular, the secrecy observation applies at a deduction premise. -/
theorem allPublic (valid : Valid s ex) (P : Row → Prop)
    (visible : ∀ x, P ⟨"K",true,[x]⟩ → Public (observed ex x))
    (pres : ∀ r ∈ rules s, ∀ i σ, Fire s ex i r σ →
      every P (r.inst E σ).premises → every P ((r.inst E σ).conclusions ++ (r.inst E σ).actions)) :
    SafeInputs s ex := by
  intro i r σ fire x hx
  apply visible
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hx
  rw [← eq]
  refine Execution.Fired.premise_invariant valid P ?_ fire p hp
  intro j u τ f hr pre a ha
  apply (every_iff _ _).mp (pres u hr j τ f _) (a.inst E τ)
  · simpa only [Rule.inst,List.map_append] using List.mem_map_of_mem (f := Fact.inst E τ) ha
  · apply (every_iff _ _).mpr
    rintro _ hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact pre q hq

theorem publicOOB (C : Setup s.theory) (valid : Valid s ex) {I R : Bool}
    (protocol : ∀ r ∈ s.theory.rules, preserves C ex 4 I R r) : SafeInputs s ex := by
  apply allPublic valid (good 4 I R (value (T := s.theory) C ex)) (fun _ h => h)
  intro r hr
  rcases List.mem_append.mp hr with normal | fresh
  · rcases List.mem_append.mp normal with prot | ded
    · exact protocol r prot
    · exact preservesDeduction C valid 4 I R r ded
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ => ⟨trivial,trivial⟩

theorem dhSecret {i σ} (fire : Fire s ex i (rf 30) σ)
    (hidden : Secret (left (observed ex (cls (keyI σ))))) : Secret (observed ex (sub σ "dh")) := by
  have gate : (observation (T := s.theory) ex σ ⟨"idR",.pub⟩ []).2 2 = true := by
    rw [publicVar fire "idR"]; rfl
  change Secret (if (observation (T := s.theory) ex σ ⟨"idR",.pub⟩ []).2 2 then
    observed ex (sub σ "dh") else zero) at hidden
  rw [ite_eq_left gate] at hidden
  exact hidden

open BluetoothClassicPairing_SecNCSecNC in
theorem privateComparison (θ : Valuation FV PV) (sorts : θ.RespectsSorts reference.sig)
    (valid : Valid .nc ex) (admitted : Reading.nc.theory.Admits ex.trace) : Privacy .nc ex := by
  have prot := protocol θ sorts valid admitted
  refine ⟨?_,?_,?_⟩
  · apply allPublic valid (Numeric.ok (T := deep) pairing ex) (fun _ h => h)
    intro r hr
    rcases List.mem_append.mp hr with normal | fresh
    · rcases List.mem_append.mp normal with rule | ded
      · exact prot r rule
      · exact Numeric.deduction pairing valid r ded
    · obtain rfl := List.mem_singleton.mp fresh
      exact fun _ _ _ _ => ⟨trivial,trivial⟩
  · intro i σ fire
    have secret := Numeric.safe pairing valid prot ((fire.firingAt valid).action (rf 30).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyI σ)))) at secret
    exact dhSecret fire (secret rfl)
  · intro i σ fire
    have secret := Numeric.safe pairing valid prot ((fire.firingAt valid).action (rf 31).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyR σ)))) at secret
    exact secret rfl

end
end Bluetooth.Contents
