import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.SingleFirstMasterKey
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.SessionOrigin

namespace spdm_pk_fs.StartKey
open Tamarin.Semantics CausalPredecessor
abbrev T := spdm_pk_fs.deep
abbrev Q := MsgE FV PV T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
abbrev row (n : String) (xs : List Q) : GFact FV PV T.sig.equations := ⟨n,false,xs⟩

private def src : TermProjection := ⟨"FirstMasterSecret",false,[.arg 0,.arg 1,.arg 2]⟩
private def dst : TermProjection := ⟨"Keys",false,[.arg 0,.arg 1,.arg 3]⟩
private def views : List TermProjection := [⟨"AppDataKey",true,[.arg 1,.arg 2,.arg 5]⟩]

theorem proof : spdm_pk_fs.StartKey := by
  intro tr adm θ _ tid _ sid _ kuid _ bind _ s1 _ s2 _ role _ t seen
  obtain ⟨u,xs,built,⟨act,data⟩,le⟩ := SpdmPK.originArgs (T := T) src dst views 6
    (by decide +kernel) (by decide +kernel) rfl adm.1 seen (k := [cls tid,cls sid,cls bind]) rfl
  change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [cls tid,cls sid,cls bind] at data
  change tr.actionOccursAt (row "FirstMasterSecret"
    [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4),cls (xs 5)]) u at act
  simp at data
  rw [data.1,data.2.1,data.2.2] at act
  exact ⟨u,xs 3,built 3,xs 4,built 4,xs 5,built 5,act,le⟩

#tamarin_check_axioms proof
end spdm_pk_fs.StartKey
