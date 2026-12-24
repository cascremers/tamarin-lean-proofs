import External.rhine.rhine_model.Naming

namespace RHINE_Protocol_NSDI23_Revision
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 16384

theorem Normal_Resolution_All.refutation : ¬ Normal_Resolution_All := by
  rintro ⟨tr, adm, holds⟩
  let b : GroundBindings RHINE_Protocol_NSDI23_Revision.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨msg_P, _, msg_zskP, _, msg_CA_P, _, msg_L1_P, _, msg_L2_P, _, time_i0, msg_C_X, _, msg_zskC_X, _, msg_CA_X, _, msg_L1_X, _, msg_L2_X, _, time_i1, time_i2, time_i3, msg_C_Y, _, msg_zskC_Y, _, msg_CA_Y, _, msg_L1_Y, _, msg_L2_Y, _, time_i4, time_i5, time_i6, msg_U1, _, msg_qid1, _, msg_qname1, _, time_j1, time_j2, msg_U2, _, msg_qid2, _, msg_qname2, _, time_j3, time_j4, msg_U3, _, msg_qid3, _, msg_qname3, built_msg_qname3, time_j5, time_j6, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨accepted, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := holds θ b.sorted
  exact noChildY adm θ b.sorted
    (.app "epoch" [(.pub "T2".toUTF8)]) msg_U3 msg_qname3 (.app "pk" [msg_zskC_Y]) msg_CA_Y msg_L1_Y msg_L2_Y built_msg_qname3 time_j6 accepted

#tamarin_check_axioms Normal_Resolution_All.refutation
end RHINE_Protocol_NSDI23_Revision
