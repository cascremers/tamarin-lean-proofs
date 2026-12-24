import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.Theory
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.SessionOrigin
import TamarinDyLean.Replay.Kernel

namespace spdm_kex_unrestricted.UniqueThreadsResp
open Tamarin.Semantics CausalPredecessor

private abbrev T := spdm_kex_unrestricted.deep
private abbrev Q := MsgE FV PV T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
private def src : TermProjection := ⟨"StartThreadR",false,[.arg 0,.arg 1,.arg 2]⟩
private def dst : TermProjection := ⟨"CurrentThreadR",false,[.arg 0,.arg 1,.arg 2]⟩
private def views : List TermProjection :=
  [⟨"StateResp",false,[.arg 0,.arg 1,.arg 2]⟩,⟨"KeyExchangeResp",false,[.arg 1,.arg 2,.arg 3]⟩]

private theorem start {tr : Trace FV PV T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {tid i r : Q} {t}
    (seen : tr.actionOccursAt ⟨dst.name,false,[tid,i,r]⟩ t) :
    ∃ u, tr.actionOccursAt ⟨src.name,false,[tid,i,r]⟩ u := by
  obtain ⟨u,xs,_,⟨act,data⟩,_⟩ := SpdmPK.originArgs (T := T) src dst views 3
    (by decide +kernel) (by decide +kernel) rfl valid seen (k := [tid,i,r]) rfl
  change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [tid,i,r] at data
  rw [← Option.some.inj data]
  exact ⟨u,act⟩

theorem proof : spdm_kex_unrestricted.UniqueThreadsResp := by
  intro tr adm θ _ tid _ i _ j _ r _ s _ t u ⟨left,right⟩
  change tr.actionOccursAt ⟨dst.name,false,[cls tid,cls i,cls r]⟩ t at left
  change tr.actionOccursAt ⟨dst.name,false,[cls tid,cls j,cls s]⟩ u at right
  obtain ⟨p,hp⟩ := start adm.1 left
  obtain ⟨q,hq⟩ := start adm.1 right
  have fresh : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument src.name 0) = true :=
    by decide +kernel
  obtain rfl : p = q := Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    fresh fresh (x := cls tid) rfl rfl hp hq
  have same := Theory.sameTimeAction adm.1 src.name (by decide +kernel) rfl rfl hp hq
  have eq := congrArg (fun f : GFact FV PV T.sig.equations => f.args) same
  change [cls tid,cls i,cls r] = [cls tid,cls j,cls s] at eq
  simp at eq
  exact ⟨Msg.cls_eq_iff.mp eq.2, Msg.cls_eq_iff.mp eq.1⟩

#tamarin_check_axioms proof
end spdm_kex_unrestricted.UniqueThreadsResp
