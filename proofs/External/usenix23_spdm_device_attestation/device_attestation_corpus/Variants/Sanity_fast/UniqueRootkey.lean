import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Theory
import TamarinDyLean.ProtocolProofs.FactProjection
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

namespace initphase_device_attestation.UniqueRootkey
open Tamarin.Semantics CausalPredecessor
private abbrev T := initphase_device_attestation.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

private theorem origin {tr : Trace FV PV T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {a b k i}
    (seen : tr.actionOccursAt ⟨"CertificateKey",false,[a,b,k]⟩ i) :
    ∃ t, tr.actionOccursAt ⟨"CreateRootCert",false,[k]⟩ t ∧ tr.actionOccursAt ⟨"RootOnce",false,[]⟩ t := by
  let target : Projection := ⟨"CertificateKey",false,some [2]⟩
  let route : Route := ⟨[⟨"CreateRootCert",false,none⟩],[⟨"RootCert",true,none⟩],[target]⟩
  obtain ⟨t,f,act,key,_⟩ := Route.sound route (by decide +kernel) [k] valid seen ⟨target,.head _,rfl⟩
  obtain rfl := matches_full.mp key
  exact ⟨t,act,Theory.coaction_prefix (T := T) valid "CreateRootCert" "RootOnce" 0 (by decide +kernel) act⟩

theorem proof : initphase_device_attestation.UniqueRootkey := by
  intro tr adm θ sorted a _ b _ p _ q _ x _ y _ i j ⟨left,right⟩
  obtain ⟨u,first,once⟩ := origin adm.1 left
  obtain ⟨v,second,twice⟩ := origin adm.1 right
  have eq : u = v := adm.2 SingleRootCert.deep
    (List.getElem_mem (l := T.restrictions) (n := 3) (by decide)) θ sorted u v ⟨once,twice⟩
  subst v
  have same := Theory.sameTimeAction (T := T) adm.1 "CreateRootCert"
    (by decide +kernel) rfl rfl first second
  have arg := congrArg (fun f => f.args[0]?) same
  exact Msg.cls_eq_iff.mp (show cls x = cls y from Option.some.inj arg)

#tamarin_check_axioms proof
end initphase_device_attestation.UniqueRootkey
