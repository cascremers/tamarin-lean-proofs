import External.imessage_pq3.model.RootGrowth
import TamarinDyLean.ProtocolProofs.ApplicationOrder

namespace iMessagePQ3.RootAcyclic
open Tamarin Tamarin.Semantics TamarinDyLean DY SessionIndex RatchetKeys RootGrowth ApplicationOrder
private abbrev T := sourceTheory
private theorem ok : SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (parts_of_report Replay.fragment).1

private noncomputable def value : Q → Bytes :=
  Quotient.lift (vl T.sig id) (fun _ _ h => ok.respects inj_id (Msg.cls_eq_iff.mpr h))

private theorem hkdf (a b : V) : value (cls (derive a b).term) =
    node "hkdf" [value (cls a.term),value (cls b.term)] := by
  change vl T.sig id (.app "hkdf" [a.term,b.term]) = _
  rw [vl_app ok.natsyms (by decide : T.sig.hasSym "hkdf" 2 = true),app_of_freeSym T.sig (f := "hkdf") (by decide +kernel)]
  rfl

private theorem prefixValue (a : V) : value (cls (left a).term) = node "prefix" [value (cls a.term)] := by
  change vl T.sig id (.app "prefix" [a.term]) = _
  rw [vl_app ok.natsyms (by decide : T.sig.hasSym "prefix" 1 = true),app_of_freeSym T.sig (f := "prefix") (by decide +kernel)]
  rfl

private theorem ratchet (m : Material) : Below (value (cls m.previous.term)) (value (cls (left m.seed).term)) := by
  have a : Child (value (cls m.previous.term)) (value (cls (derive m.dh m.previous).term)) := by
    rw [hkdf]; exact childOfNode (.tail _ (.head _))
  have b : Child (value (cls (derive m.dh m.previous).term)) (value (cls (derive (derive m.dh m.previous) m.kem).term)) := by
    rw [hkdf (derive m.dh m.previous) m.kem]; exact childOfNode (.head _)
  have c : Child (value (cls (derive (derive m.dh m.previous) m.kem).term)) (value (cls m.seed.term)) := by
    rw [Material.seed,hkdf _ m.context]; exact childOfNode (.head _)
  have d : Child (value (cls m.seed.term)) (value (cls (left m.seed).term)) := by
    rw [prefixValue]; exact childOfNode (.head _)
  exact .tail (.tail (.tail (.single a) b) c) d

private theorem compare {s x y} (h : Growth x s y) :
    if s then Below (value x) (value y) else x = y := by
  induction h with
  | initial => exact rfl
  | extend m prior ih =>
    rename_i strict
    change Below _ _
    cases strict with
    | false => exact (show x = _ from ih) ▸ ratchet m
    | true => exact Relation.TransGen.trans ih (ratchet m)

theorem noReturn {x} (h : Growth x true x) : False := ApplicationOrder.irrefl _ (compare h)

end iMessagePQ3.RootAcyclic
