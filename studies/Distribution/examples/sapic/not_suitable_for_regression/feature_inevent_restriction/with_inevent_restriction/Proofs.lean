import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.ReplayModel

namespace WithInEventRestriction
open Tamarin.Semantics

/-- The empty execution suffices, since it has no action at any time. -/
theorem notlplus_lminus_ex_proof : notlplus_lminus_ex := by
  refine ⟨[], ⟨⟨⟨Multiset.empty, []⟩, ⟨rfl, trivial, ?_⟩, rfl⟩, ?_⟩, ?_⟩
  · simp [freshValuesUnique]
  · simp [Theory.Admits, deep]
  · intro θ hθ
    refine ⟨_, hθ ⟨"x", .msg⟩, 0, ?_⟩
    rintro ⟨k, _, ⟨hk, hlen⟩, _⟩
    simp at hlen
    omega

end WithInEventRestriction
