import Distribution.examples.idbased.proofs.BP_IBS_4_Full.Theory
import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4ForwardSecrecy

namespace BP_IBS_4
open Tamarin.Semantics Signature Secrecy

theorem Strong_Forward_Secrecy_key_proof : Strong_Forward_Secrecy_key := by
  classical
  intro tr adm θ ht a ha b hb x hx y hy k hk t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  by_cases ra : ∃ kind : M, Msg.Built deep.sig kind ∧ ∃ q, rev ex (cls kind) (cls a) q ∧ q < t
  · left; left; right; exact ra
  by_cases rb : ∃ kind : M, Msg.Built deep.sig kind ∧ ∃ q, rev ex (cls kind) (cls b) q ∧ q < t
  · left; right; exact rb
  by_cases rm : ∃ id : M, Msg.Built deep.sig id ∧ ∃ q, rev ex (cls (lit "PKG")) (cls id) q
  · right; exact rm
  left; left; left
  exact forward ok adm θ ht commit (fun q h lt => ra ⟨lit "ID_SIGN",.pub _,q,h,lt⟩)
    (fun q h lt => rb ⟨lit "ID_SIGN",.pub _,q,h,lt⟩) (fun id h q rv => rm ⟨id,h,q,rv⟩)

end BP_IBS_4
