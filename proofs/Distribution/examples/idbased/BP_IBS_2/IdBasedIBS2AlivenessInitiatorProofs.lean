import Distribution.examples.idbased.BP_IBS_2.Theory
import Distribution.examples.idbased.BP_IBS_2.IdBasedIBS2InitiatorOrigin

namespace BP_IBS_2
open Tamarin.Semantics Signature

theorem alivenessInitiatorNoSignReveal_proof : alivenessInitiatorNoSignReveal := by
  classical
  intro tr adm θ ht a ha b hb k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ru : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls b]⟩ t
  · right; right; left; exact ru
  by_cases rm : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  · right; right; right; exact rm
  obtain ⟨p,hp,v,hv,j,seen⟩ := participantI ok adm θ ht commit (fun _ h => ru ⟨_,h⟩) (fun _ h => rm ⟨_,h⟩)
  exact Or.inl ⟨p,hp,v,hv,j,seen⟩
end BP_IBS_2
