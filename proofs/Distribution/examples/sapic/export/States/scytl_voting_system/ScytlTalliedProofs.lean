import Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel
import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlCorrectness

namespace Scytl_Voting_System
open Safety Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

private theorem cutOk {id x p r ec : M}
    (h : ValidCut p (key (norm id)) (vote (norm x)) r ec) :
    EqE E ec (weight (key id) (cut (cipher p (vote x) r))) ∨
    EqE E ec (cut (cipher p (weight (key id) (vote x)) r)) := by
  rcases h with rfl | rfl
  · left
    apply Msg.cls_eq_iff.mp
    simp only [weight,key,cut,cipher,vote,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm id) = Msg.cls E id from classNorm id,
      show Msg.cls E (norm x) = Msg.cls E x from classNorm x]
  · right
    apply Msg.cls_eq_iff.mp
    simp only [weight,key,cut,cipher,vote,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm id) = Msg.cls E id from classNorm id,
      show Msg.cls E (norm x) = Msg.cls E x from classNorm x]

theorem tallied_as_cast_proof : tallied_as_cast := by
  intro tr adm θ ht id _ k _ x _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let ctx : Context := ⟨ex,valid,adm,θ,ht⟩
  have happy : Happy ctx [norm id,norm k,norm x] :=
    invariant ctx (f := ⟨"HappyUser",false,[Q id,Q k,Q x]⟩) (t := t) seen
  obtain ⟨id',g,j,eq,done⟩ := happy
  simp only [List.cons.injEq] at eq
  obtain ⟨hi,hk,hj,_⟩ := eq
  subst id' j
  obtain ⟨p,s,c,w,ec,pk,z,bp,bs,bc,bw,be,bpk,bz,byCode,ballot,a,ok⟩ := done
  obtain ⟨r,ec',br,be',hpk,hc,hw,he,hz,he'⟩ := ballot
  subst pk
  let y := fc g (norm id)
  let b := box c w ec (pkey (key (norm id))) z
  have bb : Built b := pairB bc (pairB bw (pairB be (pairB bpk bz)))
  have keyEq : Q (key g) = Q k := (congrArg Q hk.symm).trans (classNorm _)
  have idEq : Q (norm id) = Q id := classNorm id
  change ex.trace.actionOccursAt ⟨"HasVoted",false,[Q p,Q (key g),Q s,Q (norm id),Q b,Q y,Q (signed s y)]⟩ a at ok
  rw [keyEq,idEq] at ok
  refine ⟨p,bp,s,bs,b,bb,y,byCode,signed s y,signB bs byCode,c,bc,w,bw,ec,be,ec',be',z,bz,r,br,a,
    ⟨⟨⟨⟨⟨⟨⟨ok,?_⟩,?_⟩,?_⟩,cutOk he⟩,?_⟩,cutOk he'⟩,EqE.refl _⟩⟩
  · apply Msg.cls_eq_iff.mp
    change Q b = Q (box c w ec (pkey (key id)) z)
    simp only [b,box,pair,pkey,key,Q,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm id) = Msg.cls E id from idEq]
  · apply Msg.cls_eq_iff.mp
    change Q c = Q (cipher p (vote x) r)
    rw [hc]
    simp only [cipher,vote,Q,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm x) = Msg.cls E x from classNorm x]
  · apply Msg.cls_eq_iff.mp
    change Q w = Q (weight (key id) (vote x))
    rw [hw]
    simp only [weight,key,vote,Q,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm id) = Msg.cls E id from idEq,
      show Msg.cls E (norm x) = Msg.cls E x from classNorm x]
  · apply Msg.cls_eq_iff.mp
    change Q z = Q (proof p (key id) c ec' w r)
    rw [hz]
    simp only [proof,pkey,key,Q,Msg.cls_app,List.map_cons,List.map_nil,
      show Msg.cls E (norm id) = Msg.cls E id from idEq]

end Scytl_Voting_System
