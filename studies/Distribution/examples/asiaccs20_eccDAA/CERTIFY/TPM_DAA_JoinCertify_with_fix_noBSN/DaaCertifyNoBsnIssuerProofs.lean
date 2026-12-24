import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics CausalPredecessor

theorem auto_restriction_single_issuer_proof : auto_restriction_single_issuer := by
  intro tr adm θ _ x _ y _ i j ⟨first, second⟩
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) deep.sig.equations
  have issuer (a : Msg FV PV) (t : Rat)
      (seen : tr.actionOccursAt ⟨"Issuer_Init", false, [cls a]⟩ t) :
      cls a = cls (.pub "Issuer".toUTF8) := by
    obtain ⟨pat, mem, σ, _, hit⟩ := Theory.action_origin adm.1 seen
    change pat ∈ [⟨"Issuer_Init", false, [.pub "Issuer"]⟩] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact (List.cons.inj (congrArg Fact.args hit)).1.symm
  exact Msg.cls_eq_iff.mp ((issuer x i first).trans (issuer y j second).symm)

end TPM_DAA_JoinCertify_with_fix_noBSN
