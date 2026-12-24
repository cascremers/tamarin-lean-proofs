import External.imessage_pq3.model.SignedPackets
import TamarinDyLean.ProtocolProofs.SymmetricProjection

namespace iMessagePQ3.EncryptedViews
open Tamarin.Semantics GroundExecution Exposure SealedExposure SessionIndex SignatureViews
open SessionEvents (T Q)
set_option maxHeartbeats 2000000

abbrev StreamValue := Q × Stream
private def regular (f : FunctionSymbolName) : ArgumentView :=
  (alternatives f).head?.getD (.primitive .opaque)

abbrev publicKey (x : SignatureViews.M) : SignatureViews.M := .app "pqpk" [x]

inductive Kind where | message | encapsulation
def Kind.enc : Kind → FunctionSymbolName | .message => "senc" | .encapsulation => "encap"
def Kind.dec : Kind → FunctionSymbolName | .message => "sdec" | .encapsulation => "decap"
def Kind.recipient : Kind → SignatureViews.M → SignatureViews.M | .message,x => x | .encapsulation,x => publicKey x
noncomputable def Kind.keyClass : Kind → Q → Q | .message,x => x | .encapsulation,x => MsgE.applySym "pqpk" [x]

private theorem classRecipient (k : Kind) (x : SignatureViews.M) : k.keyClass (cls x) = cls (k.recipient x) := by
  cases k with | message => rfl | encapsulation => exact (Msg.cls_app "pqpk" [x]).symm

private noncomputable def guarded (k : Kind) (lock : Q → Bool) (f : FunctionSymbolName) (xs : List StreamValue) : Stream :=
  match xs with
  | [body,key] => if f = k.enc then (if lock key.1 then close body.2 else body.2)
    else if f = k.dec then (if lock (k.keyClass key.1) then unlock body.2 else body.2)
    else projectView (regular f) (xs.map Prod.snd)
  | _ => projectView (regular f) (xs.map Prod.snd)

private noncomputable def act (k : Kind) (lock : Q → Bool) (f : FunctionSymbolName) (xs : List StreamValue) : Stream := by
  classical
  exact if f.text = "default" then
    (if xs[0]?.map Prod.fst = some SessionEvents.noneKey then (xs[1]?.map Prod.snd).getD blank else (xs[0]?.map Prod.snd).getD blank)
    else guarded k lock f xs

noncomputable def algebra (k : Kind) (lock : Q → Bool) (tag : Nat) : EquationModel FV PV StreamValue where
  fresh n := (cls (.fresh n),fun _ => decide (n = tag))
  pub p := (cls (.pub p),blank)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),act k lock f xs)

theorem payload (k : Kind) (lock tag) (x : SignatureViews.M) : ((algebra k lock tag).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((algebra k lock tag).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem defaultJust (k : Kind) (lock tag) (x y : SignatureViews.M) :
    ((algebra k lock tag).eval (.app "default" [.app "Just" [x],y])).2 = ((algebra k lock tag).eval x).2 := by
  classical
  have ne := Ne.symm (SessionEvents.none_ne_just x)
  change (if some (((algebra k lock tag).eval (.app "Just" [x])).1) = some SessionEvents.noneKey then _ else _) = _
  rw [payload,ite_eq_right (fun h => ne (Option.some.inj h))]
  cases k <;> rfl

private theorem defaultNone (k : Kind) (lock tag) (y : SignatureViews.M) :
    ((algebra k lock tag).eval (.app "default" [.app "None" [],y])).2 = ((algebra k lock tag).eval y).2 := by
  classical
  change (if some ((algebra k lock tag).eval (.app "None" [])).1 = some SessionEvents.noneKey then _ else _) = _
  rw [payload,ite_eq_left rfl]
  rfl

private theorem decryptEncrypt (k : Kind) (lock tag) (m key : SignatureViews.M) :
    ((algebra k lock tag).eval (.app k.dec [.app k.enc [m,k.recipient key],key])).2 = ((algebra k lock tag).eval m).2 := by
  cases k with
  | message => exact SymmetricProjection.round (lock ((algebra .message lock tag).eval key).1) _
  | encapsulation => exact SymmetricProjection.round (lock (MsgE.applySym "pqpk" [((algebra .encapsulation lock tag).eval key).1])) _

theorem respects (k : Kind) (lock : Q → Bool) (tag : Nat) : (algebra k lock tag).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15],E[16],E[17]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases k
    all_goals first
      | rfl
      | exact defaultJust .message lock tag _ _
      | exact defaultJust .encapsulation lock tag _ _
      | exact defaultNone .message lock tag _
      | exact defaultNone .encapsulation lock tag _
      | exact decryptEncrypt .message lock tag _ _
      | exact decryptEncrypt .encapsulation lock tag _ _
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

def operations (k : Kind) (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text = "default" then none else if f = k.enc ∨ f = k.dec then none else some (regular f)

noncomputable abbrev inspect (k : Kind) (lock : Q → Bool) (tag : Nat) (m : SignatureViews.M) := visible ((algebra k lock tag).eval m).2

noncomputable def observer (k : Kind) (lock : Q → Bool) (tag : Nat) : OpaqueFlow.Observer E (operations k) where
  view x := visible ((algebra k lock tag).onClass (respects k lock tag) x).2
  literal _ := rfl
  ordinary f xs op eq := by
    unfold operations at eq
    split at eq
    · contradiction
    · rename_i plain
      split at eq
      · contradiction
      · rename_i unsealed
        obtain rfl := Option.some.inj eq
        have ordinary (args : List StreamValue) : act k lock f args = projectView (regular f) (args.map Prod.snd) := by
          classical
          rw [act,ite_eq_right plain]
          unfold guarded
          split
          · rw [ite_eq_right (fun h => unsealed (.inl h)),ite_eq_right (fun h => unsealed (.inr h))]
          · rfl
        change visible (act k lock f ((algebra k lock tag).evalList xs)) = _
        rw [ordinary,visible_projectView,EquationModel.evalList_eq_map,List.map_map,List.map_map]
        rfl

theorem natural (k : Kind) (lock tag) (x : SignatureViews.M) (h : x.IsNat) : inspect k lock tag x = clear := by
  cases h <;> cases k <;> rfl

theorem sealedPayload (k : Kind) (lock tag) (body key : SignatureViews.M) (shut : lock (cls key) = true) :
    inspect k lock tag (.app k.enc [body,key]) = clear := by
  have reduce : inspect k lock tag (.app k.enc [body,key]) = visible
      (if lock ((algebra k lock tag).eval key).1 then close ((algebra k lock tag).eval body).2 else ((algebra k lock tag).eval body).2) := by cases k <;> rfl
  rw [reduce]
  rw [payload,shut,ite_eq_left rfl,visible_close]

theorem cleanPayload (k : Kind) (lock tag) (body key : SignatureViews.M) (safe : inspect k lock tag body = clear) :
    inspect k lock tag (.app k.enc [body,key]) = clear := by
  have reduce : inspect k lock tag (.app k.enc [body,key]) = visible
      (if lock ((algebra k lock tag).eval key).1 then close ((algebra k lock tag).eval body).2 else ((algebra k lock tag).eval body).2) := by cases k <;> rfl
  rw [reduce]
  split
  · exact visible_close _
  · exact safe

theorem opened (k : Kind) (lock tag) (body key : SignatureViews.M) (openKey : lock (cls (k.recipient key)) = false) :
    inspect k lock tag (.app k.dec [body,key]) = inspect k lock tag body := by
  have reduce : inspect k lock tag (.app k.dec [body,key]) = visible
      (if lock (k.keyClass ((algebra k lock tag).eval key).1) then unlock ((algebra k lock tag).eval body).2 else ((algebra k lock tag).eval body).2) := by
    cases k <;> rfl
  rw [reduce,payload,classRecipient,openKey,ite_eq_right (by decide : ¬ false = true)]

theorem defaultClean (k : Kind) (lock tag) (x y : SignatureViews.M)
    (hx : inspect k lock tag x = clear) (hy : inspect k lock tag y = clear) :
    inspect k lock tag (.app "default" [x,y]) = clear := by
  classical
  change visible (if some ((algebra k lock tag).eval x).1 = some SessionEvents.noneKey then _ else _) = clear
  split <;> assumption

end iMessagePQ3.EncryptedViews
