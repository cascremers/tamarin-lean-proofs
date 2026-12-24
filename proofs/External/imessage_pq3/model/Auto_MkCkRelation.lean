import External.imessage_pq3.model.ReplaySetup
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.TermProjection

namespace iMessagePQ3.Auto_MkCkRelation
open Tamarin.Semantics CausalPredecessor
private abbrev E := iMessagePQ3.deep.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev tag : Msg FV PV := .pub "msg_key".toUTF8

theorem proof : iMessagePQ3.Auto_MkCkRelation := by
  intro tr adm θ _ a1 _ b1 _ c1 _ d1 _ e1 _ f1 _ g1 _ h1 _ i1 _ j1 _ a2 _ b2 _ c2 _ d2 _ e2 _
    f2 _ g2 _ h2 _ i2 _ j2 _ ck1 built1 ck2 built2 mk _ t1 t2 ⟨first,second⟩
  let derivation := KeyExpr.app "hkdf" [.arg 10, .pub "msg_key"]
  have key1 := action_expression adm.1 "KeysUsed" (.arg 11) derivation (by decide +kernel) first rfl
  have key2 := action_expression adm.1 "KeysUsed" (.arg 11) derivation (by decide +kernel) second rfl
  change cls mk = MsgE.applySym "hkdf" [cls ck1,cls tag] at key1
  change cls mk = MsgE.applySym "hkdf" [cls ck2,cls tag] at key2
  have same : cls (.app "hkdf" [ck1,tag]) = cls (.app "hkdf" [ck2,tag]) := by
    simpa only [Msg.cls_app,List.map_cons,List.map_nil] using key1.symm.trans key2
  have ok : TamarinDyLean.SigOK iMessagePQ3.deep.sig :=
    TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  exact Msg.cls_eq_iff.mp (TamarinDyLean.free_application_argument ok (by decide +kernel)
    (by change iMessagePQ3.deep.sig.hasSym "hkdf" 2 = true; decide +kernel)
    (by change iMessagePQ3.deep.sig.hasSym "hkdf" 2 = true; decide +kernel) same 0 rfl rfl built1 built2)

#tamarin_check_axioms proof
end iMessagePQ3.Auto_MkCkRelation

