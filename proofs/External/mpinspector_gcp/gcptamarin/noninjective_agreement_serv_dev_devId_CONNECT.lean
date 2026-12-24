import External.mpinspector_gcp.gcptamarin.ConnectAuthentication

namespace GCPIOT.noninjective_agreement_serv_dev_devId_CONNECT
open Tamarin.Semantics ConnectAuthentication

theorem proof : GCPIOT.noninjective_agreement_serv_dev_devId_CONNECT := by
  intro tr adm θ _ a _ b hb t ht i commit
  by_cases leak : Disclosed tr i
  · exact Or.inr leak
  · obtain ⟨j,created,running⟩ := evidence adm a b t commit leak
    exact Or.inl ⟨j,running⟩

#tamarin_check_axioms proof
end GCPIOT.noninjective_agreement_serv_dev_devId_CONNECT
