import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.ReplayModel
import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.WrapDecHandleSteps

namespace EncWrapDecUnwrap
open Tamarin.Semantics Store

/-- A generated key stays outside the public part of the message algebra. -/
theorem cannot_obtain_key_proof : cannot_obtain_key := by
  intro tr adm θ sorted
  rintro ⟨i,j,h,_,k,_,created,known⟩
  obtain ⟨⟨ex,valid,rfl⟩,admit⟩ := adm
  change ex.trace.actionOccursAt ⟨"NewKey",false,[cls h,cls k]⟩ i at created
  change ex.trace.actionOccursAt ⟨"K",false,[cls k]⟩ j at known
  obtain ⟨a,rfl⟩ := indexed created
  obtain ⟨b,rfl⟩ := indexed known
  exact safe ⟨valid,admit,θ,sorted⟩ created known

end EncWrapDecUnwrap
