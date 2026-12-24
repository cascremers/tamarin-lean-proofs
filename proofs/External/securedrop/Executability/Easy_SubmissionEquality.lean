import External.securedrop.Executability.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel

namespace SecureDrop.Easy_SubmissionEquality
open Tamarin.Semantics CausalPredecessor

private def route : Route :=
  ⟨[⟨"Submit",false,none⟩],[⟨"Submission",true,some [1,2]⟩],[⟨"IsSubmission",false,none⟩]⟩

theorem proof : SecureDrop.Easy_SubmissionEquality := by
  intro tr adm θ _ id _ c1 _ c2 _ t1 t2 ⟨observed,submitted⟩
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) SecureDrop.deep.sig.equations
  obtain ⟨u,f,record,matchKey,_⟩ := route.sound (by decide +kernel) [cls id,cls c1] adm.1 observed (matches_full.mpr rfl)
  obtain rfl := matches_full.mp matchKey
  change tr.actionOccursAt ⟨"Submit",false,[cls id,cls c2]⟩ t2 at submitted
  have times := Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by change (SecureDrop.deep.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Submit" 0) = true; decide +kernel)
    (by change (SecureDrop.deep.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Submit" 0) = true; decide +kernel)
    rfl rfl record submitted
  subst u
  have eq := Theory.sameTimeAction adm.1 "Submit" (by decide +kernel) rfl rfl record submitted
  exact Msg.cls_eq_iff.mp (Option.some.inj (congrArg (fun g => g.args[1]?) eq))

#tamarin_check_axioms proof
end SecureDrop.Easy_SubmissionEquality

