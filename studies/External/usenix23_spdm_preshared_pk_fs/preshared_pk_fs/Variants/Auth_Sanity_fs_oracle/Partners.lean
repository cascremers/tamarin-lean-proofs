import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.StartKey

namespace spdm_pk_fs.Partners
open Tamarin.Semantics CausalPredecessor StartKey

private def src : TermProjection := ⟨"FirstMasterSecret",false,[.arg 0,.arg 1,.arg 2,.arg 3,.arg 4]⟩
private def views : List TermProjection :=
  [⟨"AppDataKey",true,[.arg 1,.arg 2,.arg 5,.arg 3,.arg 4]⟩]

variable {tr : Trace FV PV T.sig.equations}

theorem unique (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t u tid sid b c i j r s x y}
    (first : tr.actionOccursAt (row "FirstMasterSecret" [tid,sid,b,i,r,x]) t)
    (second : tr.actionOccursAt (row "FirstMasterSecret" [tid,sid,c,j,s,y]) u) :
    i = j ∧ r = s ∧ b = c := by
  obtain rfl : t = u := IndexedBudget.uniqueTime (T := T)
    [("KeyExchangeInit",0),("KeyExchangeResp",0)] [("FirstMasterSecret",1)]
    (by decide +kernel) (by decide +kernel) valid sid rfl rfl first second
  have same := Theory.sameTimeAction valid "FirstMasterSecret" (by decide +kernel) rfl rfl first second
  have eq := congrArg (fun f : GFact FV PV T.sig.equations => f.args) same
  change [tid,sid,b,i,r,x] = [tid,sid,c,j,s,y] at eq
  simp at eq
  exact ⟨eq.2.1,eq.2.2.1,eq.1⟩

def update (name : String) : TermProjection := ⟨name,false,[.arg 0,.arg 1,.arg 2,.arg 3,.arg 4]⟩
def checked (name : String) :=
  (T.protocolAndDeductionRules ++ [freshRule]).all (SpdmPK.carries src (update name) views)

theorem start (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (name : String) (ok : checked name = true) {t tid sid b i r x y}
    (seen : tr.actionOccursAt (row name [tid,sid,b,i,r,x,y]) t) :
    ∃ u z, tr.actionOccursAt (row "FirstMasterSecret" [tid,sid,b,i,r,z]) u := by
  obtain ⟨u,xs,_,⟨act,data⟩,_⟩ := SpdmPK.originArgs (T := T) src (update name) views 6
    ok (by decide +kernel) rfl valid seen (k := [tid,sid,b,i,r]) (by
      simp [TermProjection.ground,TermProjection.key,update,KeyExpr.evals,KeyExpr.eval])
  change some [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4)] = some [tid,sid,b,i,r] at data
  change tr.actionOccursAt (row "FirstMasterSecret"
    [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4),cls (xs 5)]) u at act
  simp at data
  rw [data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2] at act
  exact ⟨u,_,act⟩

end spdm_pk_fs.Partners
