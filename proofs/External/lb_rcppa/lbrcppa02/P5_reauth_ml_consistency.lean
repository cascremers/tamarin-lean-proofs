import External.lb_rcppa.lbrcppa02.Flow

namespace LB_RCPPA.P5_reauth_ml_consistency
open Tamarin.Semantics Flow

theorem proof : LB_RCPPA.P5_reauth_ml_consistency := by
  intro tr adm θ sorted vid hv ppid hp old ho new hn id hi t seen
  obtain ⟨j,f,request,forward,jf,ft⟩ := requestAndForward adm.1 seen
  have law := adm.2 LB_RCPPA.reauth_state_consistency.deep
    (List.getElem_mem (l := T.restrictions) (n := 21) (by decide))
  obtain ⟨k,transfer,_,kt,_⟩ := law θ sorted vid hv ppid hp old ho new hn id hi j t ⟨request,seen⟩
  obtain ⟨processed,l,found,lk⟩ := transferOrigin adm.1 transfer
  exact ⟨l,k,found,transfer,lk,kt⟩

#tamarin_check_axioms proof
end LB_RCPPA.P5_reauth_ml_consistency
