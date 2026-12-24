import External.imessage_pq3.model.OwnKey
import TamarinDyLean.ProtocolProofs.NumericSubterm

namespace iMessagePQ3.RatchetConnection
open Tamarin.Semantics SessionIndex SessionEvents
variable {tr : Trace FV PV E}
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
private abbrev M := Msg FV PV
private abbrev next (n : M) : M := .app "%+" [n,one]
private abbrev role (s : String) := cls (.pub s.toUTF8)
private abbrev generator := cls (.pub "g".toUTF8)

private theorem ok : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem numericAC : TamarinDyLean.NumericSubterm.Preserves T.sig.acEquations := by
  intro r hr θ
  change r ∈ [(acEqs "mult")[0],(acEqs "mult")[1],(acEqs "%+")[0],(acEqs "%+")[1]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact iff_of_false (TamarinDyLean.not_isNat_of_ne (by decide : "mult" ≠ "%1") (by decide) _)
      (TamarinDyLean.not_isNat_of_ne (by decide : "mult" ≠ "%1") (by decide) _)
  · exact iff_of_false (TamarinDyLean.not_isNat_of_ne (by decide : "mult" ≠ "%1") (by decide) _)
      (TamarinDyLean.not_isNat_of_ne (by decide : "mult" ≠ "%1") (by decide) _)
  · change Msg.IsNat (.app "%+" [θ 0,.app "%+" [θ 1,θ 2]]) ↔ Msg.IsNat (.app "%+" [.app "%+" [θ 0,θ 1],θ 2])
    simp only [TamarinDyLean.isNat_plus_iff,and_assoc]
  · change Msg.IsNat (.app "%+" [θ 0,θ 1]) ↔ Msg.IsNat (.app "%+" [θ 1,θ 0])
    simp only [TamarinDyLean.isNat_plus_iff,and_comm]

private theorem distinctRoles : role "S" ≠ role "R" := by
  intro eq
  have v := ok.respects TamarinDyLean.inj_id eq
  change TamarinDyLean.vl T.sig id (.pub "S".toUTF8) = TamarinDyLean.vl T.sig id (.pub "R".toUTF8) at v
  rw [TamarinDyLean.vl_pub,TamarinDyLean.vl_pub] at v
  exact (by decide : "S".toUTF8 ≠ "R".toUTF8) (TamarinDyLean.pvOf_inj v)

private def Direction (tr : Trace FV PV E) (t : Rat) (side : Q) :=
  (side = role "S" → tr.actionOccursAt (row "ToSender" []) t) ∧
  (side = role "R" → tr.actionOccursAt (row "ToReceiver" []) t)

private noncomputable def keys (xs : List Q) : List Q := [
  atIndex xs 7,MsgE.applySym "exp" [generator,atIndex xs 4],atIndex xs 8,
  MsgE.applySym "exp" [atIndex xs 8,atIndex xs 4],MsgE.applySym "pqpk" [atIndex xs 5],
  atIndex xs 9,atIndex xs 10,atIndex xs 11,atIndex xs 12,atIndex xs 13]

private def Source (tr : Trace FV PV E) (t : Rat) (id index side me peer : Q) (xs : List Q) :=
  ∃ (n bound : M), n.IsNat ∧ bound.IsNat ∧ cls bound = index ∧ n.ones ≤ bound.ones ∧
    ∃ u, u ≤ t ∧ tr.actionOccursAt (row "SessionInfo" [id,cls n,me,peer]) u ∧
      tr.actionOccursAt (row "PublicKeyRatchet" xs) u ∧ Direction tr u side

private abbrev stored (tr : Trace FV PV E) (t : Rat) (f : GFact FV PV E) :=
  Source tr t (atIndex f.args 0) (atIndex f.args 1) (atIndex f.args 2) (atIndex f.args 3) (atIndex f.args 6) (keys f.args)

private theorem step {u t id side me peer xs} (n : M) (sorted : n.IsNat)
    (previous : Source tr u id (cls n) side me peer xs) (lt : u < t) :
    Source tr t id (cls (next n)) side me peer xs := by
  obtain ⟨a,b,ha,hb,eq,le,v,vu,events⟩ := previous
  have sizes := TamarinDyLean.NumericSubterm.sameSize ok rfl hb sorted eq
  refine ⟨a,next n,ha,.plus sorted .one,rfl,?_,v,Std.le_trans vu (Std.le_of_lt lt),events⟩
  simp [next,one,Term.ones]
  omega

private theorem powClass (x y : M) : MsgE.applySym "exp" [cls x,cls y] = cls (.app "exp" [x,y]) :=
  (Msg.cls_app "exp" [x,y]).symm
private theorem pkClass (x : M) : MsgE.applySym "pqpk" [cls x] = cls (.app "pqpk" [x]) :=
  (Msg.cls_app "pqpk" [x]).symm

private theorem predecessor {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Session") :
    ∃ u, u < t ∧ stored tr u (p.inst E σ) := by
  apply fire.tracked_premise ["Session"] (stored tr) _ p hp (by simp [name])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have sorted : one.IsNat := .one
    refine ⟨one,one,sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[12].actions[1] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [pkClass]
      exact current.action R[12].actions[4] (List.getElem_mem ..)
    · exact ⟨fun _ => current.action R[12].actions[6] (List.getElem_mem ..),fun eq => (distinctRoles eq).elim⟩
  · obtain ⟨u,lt,previous⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    exact step (σ ⟨"i",.nat⟩) (current.sorted ⟨"i",.nat⟩) previous lt
  · have sorted : one.IsNat := .one
    refine ⟨one,one,sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[14].actions[7] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [pkClass]
      exact current.action R[14].actions[10] (List.getElem_mem ..)
    · exact ⟨fun eq => (distinctRoles eq.symm).elim,fun _ => current.action R[14].actions[12] (List.getElem_mem ..)⟩
  · obtain ⟨u,lt,previous⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact step (σ ⟨"i",.nat⟩) (current.sorted ⟨"i",.nat⟩) previous lt
  · have sorted : (next (σ ⟨"i",.nat⟩)).IsNat := .plus (current.sorted ⟨"i",.nat⟩) .one
    refine ⟨(next (σ ⟨"i",.nat⟩)),(next (σ ⟨"i",.nat⟩)),sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[18].actions[1] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (.app "default" [σ ⟨"maybeNewKemSk",.msg⟩, σ ⟨"oldKemSk",.fresh⟩])],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [OwnKey.choicePublic current R[18].premises[5] (List.getElem_mem ..) rfl
        (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩))
        (sk := σ ⟨"maybeNewKemSk",.msg⟩) (pk := σ ⟨"maybeMyNewKemPk",.msg⟩) (σ ⟨"oldKemSk",.fresh⟩) rfl]
      exact current.action R[18].actions[2] (List.getElem_mem ..)
    · exact ⟨fun _ => current.action R[18].actions[4] (List.getElem_mem ..),fun eq => (distinctRoles eq).elim⟩
  · have sorted : (next (σ ⟨"i",.nat⟩)).IsNat := .plus (current.sorted ⟨"i",.nat⟩) .one
    refine ⟨(next (σ ⟨"i",.nat⟩)),(next (σ ⟨"i",.nat⟩)),sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[19].actions[1] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (.app "default" [σ ⟨"maybeNewKemSk",.msg⟩, σ ⟨"oldKemSk",.fresh⟩])],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [OwnKey.choicePublic current R[19].premises[4] (List.getElem_mem ..) rfl
        (me := cls (σ ⟨"Me",.pub⟩)) (peer := cls (σ ⟨"Them",.pub⟩))
        (sk := σ ⟨"maybeNewKemSk",.msg⟩) (pk := σ ⟨"maybeMyNewKemPk",.msg⟩) (σ ⟨"oldKemSk",.fresh⟩) rfl]
      exact current.action R[19].actions[2] (List.getElem_mem ..)
    · exact ⟨fun _ => current.action R[19].actions[4] (List.getElem_mem ..),fun eq => (distinctRoles eq).elim⟩
  · have sorted : (next (σ ⟨"i",.nat⟩)).IsNat := .plus (current.sorted ⟨"i",.nat⟩) .one
    refine ⟨(next (σ ⟨"i",.nat⟩)),(next (σ ⟨"i",.nat⟩)),sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[20].actions[5] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [pkClass]
      exact current.action R[20].actions[6] (List.getElem_mem ..)
    · exact ⟨fun eq => (distinctRoles eq.symm).elim,fun _ => current.action R[20].actions[8] (List.getElem_mem ..)⟩
  · have sorted : (next (σ ⟨"i",.nat⟩)).IsNat := .plus (current.sorted ⟨"i",.nat⟩) .one
    refine ⟨(next (σ ⟨"i",.nat⟩)),(next (σ ⟨"i",.nat⟩)),sorted,sorted,rfl,Nat.le_refl _,t,Std.le_refl _,
      current.action R[21].actions[6] (List.getElem_mem ..),?_,?_⟩
    · change tr.actionOccursAt (row "PublicKeyRatchet" [_,MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],_,MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],_,_,_,_,_]) t
      rw [powClass,powClass]
      rw [pkClass]
      exact current.action R[21].actions[7] (List.getElem_mem ..)
    · exact ⟨fun eq => (distinctRoles eq.symm).elim,fun _ => current.action R[21].actions[9] (List.getElem_mem ..)⟩

theorem sender {t σ} (fire : FiringAt T tr t R[13] σ) :
    ∃ (startIndex : M), startIndex.Built T.sig ∧ ∃ u,
      tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls startIndex,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) u ∧
      tr.actionOccursAt (row "PublicKeyRatchet" [cls (σ ⟨"theirIdPk",.msg⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩]),cls (σ ⟨"theirEcdhPk",.msg⟩),cls (.app "exp" [σ ⟨"theirEcdhPk",.msg⟩, σ ⟨"ecdhSk",.fresh⟩]),cls (.app "pqpk" [σ ⟨"kemSk",.fresh⟩]),cls (σ ⟨"maybeTheirKemPk",.msg⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩),cls (σ ⟨"kemSS",.msg⟩),cls (σ ⟨"encapPk",.msg⟩),cls (σ ⟨"rootKey",.msg⟩)]) u ∧ tr.actionOccursAt (row "ToSender" []) u ∧
      u < t ∧ Subterm T.sig startIndex (next (σ ⟨"i",.nat⟩)) := by
  obtain ⟨v,vt,n,b,hn,hb,eq,le,u,uv,session,ratchet,dir⟩ := predecessor fire R[13].premises[2] (List.getElem_mem ..) rfl
  have hi := fire.sorted ⟨"i",.nat⟩
  have sizes := TamarinDyLean.NumericSubterm.sameSize ok rfl hb hi eq
  refine ⟨n,.nat _ rfl hn,u,session,?_,dir.1 rfl,Std.lt_of_le_of_lt uv vt,?_⟩
  · change tr.actionOccursAt (row "PublicKeyRatchet" [cls (σ ⟨"theirIdPk",.msg⟩),MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],cls (σ ⟨"theirEcdhPk",.msg⟩),MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],cls (σ ⟨"maybeTheirKemPk",.msg⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩),cls (σ ⟨"kemSS",.msg⟩),cls (σ ⟨"encapPk",.msg⟩),cls (σ ⟨"rootKey",.msg⟩)]) u at ratchet
    rw [powClass,powClass,pkClass] at ratchet
    exact ratchet
  · apply TamarinDyLean.NumericSubterm.of_lt rfl numericAC (by decide +kernel) hn (.plus hi .one) rfl rfl
    change n.ones < (next (σ ⟨"i",.nat⟩)).ones
    simp [next,one,Term.ones]
    omega

theorem receiver {t σ} (fire : FiringAt T tr t R[15] σ) :
    ∃ (startIndex : M), startIndex.Built T.sig ∧ ∃ u,
      tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls startIndex,cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩)]) u ∧
      tr.actionOccursAt (row "PublicKeyRatchet" [cls (σ ⟨"theirIdPk",.msg⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩]),cls (σ ⟨"theirEcdhPk",.msg⟩),cls (.app "exp" [σ ⟨"theirEcdhPk",.msg⟩, σ ⟨"ecdhSk",.fresh⟩]),cls (.app "pqpk" [σ ⟨"kemSk",.fresh⟩]),cls (σ ⟨"maybeTheirKemPk",.msg⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩),cls (σ ⟨"kemSS",.msg⟩),cls (σ ⟨"encapPk",.msg⟩),cls (σ ⟨"rootKey",.msg⟩)]) u ∧ tr.actionOccursAt (row "ToReceiver" []) u ∧
      u < t ∧ Subterm T.sig startIndex (next (σ ⟨"i",.nat⟩)) := by
  obtain ⟨v,vt,n,b,hn,hb,eq,le,u,uv,session,ratchet,dir⟩ := predecessor fire R[15].premises[1] (List.getElem_mem ..) rfl
  have hi := fire.sorted ⟨"i",.nat⟩
  have sizes := TamarinDyLean.NumericSubterm.sameSize ok rfl hb hi eq
  refine ⟨n,.nat _ rfl hn,u,session,?_,dir.2 rfl,Std.lt_of_le_of_lt uv vt,?_⟩
  · change tr.actionOccursAt (row "PublicKeyRatchet" [cls (σ ⟨"theirIdPk",.msg⟩),MsgE.applySym "exp" [cls (.pub "g".toUTF8),cls (σ ⟨"ecdhSk",.fresh⟩)],cls (σ ⟨"theirEcdhPk",.msg⟩),MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)],MsgE.applySym "pqpk" [cls (σ ⟨"kemSk",.fresh⟩)],cls (σ ⟨"maybeTheirKemPk",.msg⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩),cls (σ ⟨"kemSS",.msg⟩),cls (σ ⟨"encapPk",.msg⟩),cls (σ ⟨"rootKey",.msg⟩)]) u at ratchet
    rw [powClass,powClass,pkClass] at ratchet
    exact ratchet
  · apply TamarinDyLean.NumericSubterm.of_lt rfl numericAC (by decide +kernel) hn (.plus hi .one) rfl rfl
    change n.ones < (next (σ ⟨"i",.nat⟩)).ones
    simp [next,one,Term.ones]
    omega

end iMessagePQ3.RatchetConnection
