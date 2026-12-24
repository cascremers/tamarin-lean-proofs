import External.rhine.rhine_model.Naming

namespace RHINE_Protocol_NSDI23_Revision
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 16384

theorem Normal_Resolution_Child_T2.refutation : ¬ Normal_Resolution_Child_T2 := by
  rintro ⟨tr, adm, holds⟩
  let b : GroundBindings RHINE_Protocol_NSDI23_Revision.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨msg_P, _, msg_C, _, msg_zskC, _, msg_CA, _, msg_L1, _, msg_L2, _, msg_U, _, msg_qid, _, msg_qname, built_msg_qname, time_i1, time_i2, time_i3, time_j1, time_j2, ⟨_, ⟨_, ⟨_, ⟨_, ⟨accepted, _⟩⟩⟩⟩⟩⟩ := holds θ b.sorted
  exact noChildY adm θ b.sorted
    (.app "epoch" [(.pub "T2".toUTF8)]) msg_U msg_qname (.app "pk" [msg_zskC]) msg_CA msg_L1 msg_L2 built_msg_qname time_j2 accepted

#tamarin_check_axioms Normal_Resolution_Child_T2.refutation
end RHINE_Protocol_NSDI23_Revision
