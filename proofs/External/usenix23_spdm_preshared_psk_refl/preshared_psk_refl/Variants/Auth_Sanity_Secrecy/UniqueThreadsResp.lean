import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.Replay.Kernel

namespace spdm_psk_refl.UniqueThreadsResp
open Tamarin.Semantics CausalPredecessor
private abbrev T := spdm_psk_refl.deep

/-- Each state transition preserves the thread ID and both device IDs, even
when a session ID is prepended to the state during key exchange. -/
private theorem start {tr : Trace FV PV T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {args t}
    (seen : tr.actionOccursAt ⟨"CurrentThreadR",false,args⟩ t) :
    ∃ u, tr.actionOccursAt ⟨"StartThreadR",false,args⟩ u := by
  by_cases now : tr.actionOccursAt ⟨"StartThreadR",false,args⟩ t
  · exact ⟨t,now⟩
  obtain ⟨u,first,_⟩ := fullPredecessorUnlessSame T "StartThreadR" "CurrentThreadR"
    [⟨"StateResp",false,some [0,1,2]⟩,⟨"KeyExchangeResp",false,some [1,2,3]⟩]
    (by decide +kernel) (by decide +kernel) valid seen now
  exact ⟨u,first⟩

theorem proof : spdm_psk_refl.UniqueThreadsResp := by
  intro tr adm θ _ tid _ a1 _ a2 _ b1 _ b2 _ i j ⟨a,b⟩
  obtain ⟨u,first⟩ := start adm.1 a
  obtain ⟨v,second⟩ := start adm.1 b
  have fresh : (T.protocolAndDeductionRules ++ [freshRule]).all
      (·.freshArgument "StartThreadR" 0) = true := by decide +kernel
  have eq := Theory.fresh_action_time (T := T) adm.1 (by decide +kernel) 0 0
    fresh fresh rfl rfl first second
  subst v
  have same := Theory.sameTimeAction (T := T) adm.1 "StartThreadR"
    (by decide +kernel) rfl rfl first second
  have args := congrArg Fact.args same
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
  change [cls tid,cls a1,cls b1] = [cls tid,cls a2,cls b2] at args
  simp only [List.cons.injEq, true_and, and_true] at args
  exact ⟨Msg.cls_eq_iff.mp args.2,Msg.cls_eq_iff.mp args.1⟩

#tamarin_check_axioms proof
end spdm_psk_refl.UniqueThreadsResp
