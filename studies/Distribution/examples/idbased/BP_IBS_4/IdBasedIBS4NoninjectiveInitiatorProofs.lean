import Distribution.examples.idbased.BP_IBS_4.Theory
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4SessionAgreement

namespace BP_IBS_4
open Tamarin.Semantics Signature

theorem noninjectiveagreemenInitiatorNoSignReveal_proof : noninjectiveagreemenInitiatorNoSignReveal := by
  classical
  intro tr adm θ ht a ha b hb k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ru : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls b]⟩ t
  · right; right; left; exact ru
  by_cases rm : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  · right; right; right; exact rm
  exact Or.inl (agreedI ok adm θ ht commit (fun _ h => ru ⟨_,h⟩) (fun _ h => rm ⟨_,h⟩))
end BP_IBS_4
