import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.AcOTYT06Authentication

namespace OTYT06.AcAuthentication

theorem alive_tag_proof : alive_tag := by
  intro tr h _ hres k1 kp r kpr i hi
  obtain ⟨_,j,reply,_,_⟩ := timed_tag_response h hres hi
  exact ⟨j,reply⟩

end OTYT06.AcAuthentication
