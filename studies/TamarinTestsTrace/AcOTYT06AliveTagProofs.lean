import TamarinTestsAlt3.BeyondACXorOTYT06
import TamarinTestsTrace.AcOTYT06Authentication

namespace OTYT06.AcAuthentication

theorem alive_tag_proof : alive_tag := by
  intro tr h _ hres k1 kp r kpr i hi
  obtain ⟨_,j,reply,_,_⟩ := timed_tag_response h hres hi
  exact ⟨j,reply⟩

end OTYT06.AcAuthentication
