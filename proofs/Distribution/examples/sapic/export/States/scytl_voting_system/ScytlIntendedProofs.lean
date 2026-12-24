import Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel
import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlCorrectness

namespace Scytl_Voting_System
open Safety Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

theorem cast_as_intended_proof : cast_as_intended := by
  intro tr adm θ ht p _ k _ sk _ seed _ b _ y _ sig _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let ctx : Context := ⟨ex,valid,adm,θ,ht⟩
  have cast : Cast ctx [norm p,norm k,norm sk,honest (norm seed),norm b,norm y,norm sig] :=
    invariant ctx (f := ⟨"HasVoted",false,[Q p,Q k,Q sk,Q (honest seed),Q b,Q y,Q sig]⟩)
      (t := t) seen
  obtain ⟨p',g,s,id,c,w,ec,pk,z,d,j,eq,bj,bc,bw,be,bz,ballot,consent⟩ := cast
  simp only [List.cons.injEq] at eq
  obtain ⟨hp,hk,_,hi,hb,_⟩ := eq
  subst p' id
  obtain ⟨a,ok⟩ := consent (norm seed) rfl
  obtain ⟨r,_,br,_,hpk,hc,_⟩ := ballot
  subst pk
  have keyEq : Q (key g) = Q k := (congrArg Q hk.symm).trans (classNorm _)
  have idEq : Q (honest (norm seed)) = Q (honest seed) := classNorm (honest seed)
  change ex.trace.actionOccursAt ⟨"Confirmed",false,[Q (honest (norm seed)),Q (key g),Q j]⟩ a at ok
  rw [keyEq,idEq] at ok
  refine ⟨j,bj,c,bc,w,bw,ec,be,z,bz,r,br,a,⟨ok,?_⟩,?_⟩
  · apply Msg.cls_eq_iff.mp
    change Q b = Q (box c w ec (pkey (key (honest seed))) z)
    rw [← classNorm b,hb]
    simp only [box,pair,pkey,key,Q,Msg.cls_app,List.map_cons,List.map_nil,show Msg.cls E (honest (norm seed)) = Msg.cls E (honest seed) from idEq]
  · apply Msg.cls_eq_iff.mp
    change Q c = Q (cipher p (vote j) r)
    rw [hc]
    simp only [cipher,Msg.cls_app,List.map_cons,List.map_nil,Q,show Msg.cls E (norm p) = Msg.cls E p from classNorm p]

end Scytl_Voting_System
