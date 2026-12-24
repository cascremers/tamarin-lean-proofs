import Distribution.examples.idbased.proofs.BP_IBS_2_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_2_Full.IdBasedPrintedIBS2InitiatorOrigin

namespace BP_IBS_2
open Tamarin.Semantics Signature

theorem alivenessInitiatorNoSignReveal_proof : alivenessInitiatorNoSignReveal := by
  classical
  intro tr adm θ ht a ha b hb k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ru : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "ID_SIGN"),cls b]⟩ t
  · left; right; exact ru
  by_cases rm : ∃ t, ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls (lit "SIGN")]⟩ t
  · right; exact rm
  obtain ⟨p,hp,v,hv,j,seen⟩ := participantI ok adm θ ht commit (fun _ h => ru ⟨_,h⟩) (fun _ h => rm ⟨_,h⟩)
  left; left; left
  exact ⟨p,hp,v,hv,j,seen⟩
end BP_IBS_2
