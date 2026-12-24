import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionOrigin
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace WithoutInEventRestriction
open Tamarin.Semantics GroundExecution

/-- Neither process rule nor any built-in rule logs A. -/
theorem lplus_lminus_ex_refutation : ¬ lplus_lminus_ex := by
  rintro ⟨tr, ⟨valid, _⟩, models⟩
  let b : GroundBindings deep.sig := {}
  obtain ⟨t, seen⟩ := models ⟨b.subst, fun _ => 0⟩ b.sorted
  obtain ⟨a, ha, _⟩ := deep.action_origin valid seen
  change a ∈ deep.actionPatterns "A" at ha
  have none : deep.actionPatterns "A" = [] := by decide +kernel
  simp [none] at ha

/-- The unguarded time variable ranges over all rationals. No action
    occurs at time zero since trace positions start at one. -/
theorem notlplus_lminus_all_proof : notlplus_lminus_all := by
  intro tr _ θ hθ
  refine ⟨_, hθ ⟨"x", .msg⟩, 0, ?_⟩
  rintro ⟨k, hk, ⟨hpos, _⟩, _⟩
  change (0 : Rat) = k at hk
  have : 0 = k := Rat.natCast_inj.mp hk
  omega

end WithoutInEventRestriction
