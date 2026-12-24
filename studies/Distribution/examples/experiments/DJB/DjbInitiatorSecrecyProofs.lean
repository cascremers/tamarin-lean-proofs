import Distribution.examples.experiments.DJB.Theory
import Distribution.examples.experiments.DJB.DjbSecrecy
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace DJB
open Tamarin.Semantics Protection
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The encrypted response identifies a fresh server share before client
acceptance. Subsequent disclosure of either static key leaves the resulting
shared secret protected unless the client or its matching partner reveals it. -/
theorem KI_Perfect_Forward_Secrecy_I_proof : KI_Perfect_Forward_Secrecy_I := by
  intro tr adm θ sorted
  rintro ⟨ttest,_,I,_,server,_,key,_,i,k,hki,_,hkr,_,ha,_,hr,hobs,hs,hp⟩
  obtain ⟨ex,ok,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "AcceptedI" [Q ttest,Q I,Q server,Q hki,Q hkr,Q key]) i at ha
  obtain ⟨ep,found,σ,n,f,rfl,eq⟩ := Execution.fired_of_action (T := deep) ok ha
  change ep ∈ [(R[2],R[2].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have et : Q (F σ "ekI") = Q ttest := congrArg (field 0) eq
  have ei : Q (P σ "I") = Q I := congrArg (field 1) eq
  have er : Q (P σ "R") = Q server := congrArg (field 2) eq
  have exi : Q (share (F σ "ekI")) = Q hki := congrArg (field 3) eq
  have eyr : Q (V σ "Y") = Q hkr := congrArg (field 4) eq
  have ek : Q (ikey σ) = Q key := congrArg (field 5) eq
  have test : Test ex n σ := by
    refine ⟨ok,f,?_,?_,?_⟩
    · intro j lt rev
      rw [er] at rev
      exact hr ⟨tick j,rev,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
    · rintro ⟨j,rev⟩
      rw [et] at rev
      exact hs ⟨tick j,rev⟩
    · rintro j τ g ci cr cx cy ⟨u,rev⟩
      have bt : (F τ "ekR").Built deep.sig := by
        obtain ⟨z,h⟩ := g.sorted ⟨"ekR",.fresh⟩
        unfold F; rw [h]; exact .fresh _
      let pk := (R[4].actions[0].args[5]).inst τ
      have bk : pk.Built deep.sig := deep.built_term (by intro h; contradiction) g.sorted R[4].actions[0].args[5] (by decide +kernel)
      apply hp
      refine ⟨tick u,tick j,F τ "ekR",bt,pk,bk,rev,?_⟩
      change ex.trace.actionOccursAt (row "AcceptedR" [Q (F τ "ekR"),Q I,Q server,Q hki,Q hkr,Q pk]) (tick j)
      rw [← ei,← er,← exi,← eyr,← ci,← cr,← cx,← cy]
      exact (g.firingAt ok).action _ (.head _)
  change ex.trace.actionOccursAt (row "K" [Q key]) k at hobs
  rw [← ek] at hobs
  exact hidden test hobs

end DJB
