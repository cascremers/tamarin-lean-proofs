import External.securedrop.Executability.PrivateKeys
import TamarinDyLean.ProtocolProofs.SealedProjection
import TamarinDyLean.ProtocolProofs.OpaqueFlow

namespace SecureDrop.SubmissionSeal
open Tamarin.Semantics GroundExecution Exposure CipherFields
open SealedExposure (Stream fork close project unlock projectView visible blank visible_fork visible_close)
set_option maxHeartbeats 1500000
abbrev StreamValue := C × Stream

noncomputable def operate (lock : C → Bool) (f : FunctionSymbolName) (xs : List StreamValue) : Stream :=
  match f.text,xs with
  | "APKE_Enc",[_,key,body,ad,_] => fork (if lock key.1 then close body.2 else body.2) ad.2
  | "APKE_Dec_Adversary",[ct,key] =>
    let body := project false ct.2
    if lock (MsgE.applySym "pk" [key.1]) then unlock body else body
  | _,_ => projectView (PrivateKeys.ops f) (xs.map Prod.snd)

noncomputable def model (lock : C → Bool) (tag : Nat) : EquationModel FV PV StreamValue where
  fresh n := (cls (.fresh n),fun _ => decide (n = tag))
  pub s := (cls (.pub s),blank)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),operate lock f xs)

theorem payload (lock tag) (x : M) : ((model lock tag).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((model lock tag).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

private theorem round (b : Bool) (x : Stream) :
    (if b then unlock (if b then close x else x) else (if b then close x else x)) = x := by
  cases b <;> rfl

theorem laws (lock tag) : (model lock tag).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact round _ _
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

noncomputable abbrev inspect (lock tag) (x : M) := visible ((model lock tag).eval x).2
noncomputable abbrev view (lock tag) (x : C) := visible ((model lock tag).onClass (laws lock tag) x).2

theorem protectedPayload {lock tag} (auth key body ad info : M) (yes : lock (cls key) = true)
    (clean : inspect lock tag ad = clear) : inspect lock tag (.app "APKE_Enc" [auth,key,body,ad,info]) = clear := by
  change visible (fork (if lock ((model lock tag).eval key).1 then close _ else _) _) = _
  rw [payload,yes,ite_eq_left rfl,visible_fork,visible_close,show visible ((model lock tag).eval ad).2 = clear from clean]
  funext p
  cases p with
  | nil => rfl
  | cons s p => cases s <;> rfl

def ops (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text = "APKE_Enc" ∨ f.text = "APKE_Dec_Adversary" then none else some (PrivateKeys.ops f)

private theorem ordinary (lock : C → Bool) (f : FunctionSymbolName) (xs : List StreamValue)
    (plain : ¬(f.text = "APKE_Enc" ∨ f.text = "APKE_Dec_Adversary")) :
    operate lock f xs = projectView (PrivateKeys.ops f) (xs.map Prod.snd) := by
  unfold operate
  split <;> first | rfl | exact False.elim (plain (.inl rfl)) | exact False.elim (plain (.inr rfl)) | grind

noncomputable def observer (lock : C → Bool) (tag : Nat) : OpaqueFlow.Observer E ops where
  view := view lock tag
  literal _ := rfl
  ordinary f xs op eq := by
    unfold ops at eq
    split at eq
    · contradiction
    · rename_i plain
      obtain rfl := Option.some.inj eq
      change visible (operate lock f ((model lock tag).evalList xs)) = _
      rw [ordinary _ _ _ plain,SealedExposure.visible_projectView,EquationModel.evalList_eq_map,List.map_map,List.map_map]
      rfl

theorem cleanPayload {lock tag} (auth key body ad info : M) (safe : inspect lock tag body = clear)
    (clean : inspect lock tag ad = clear) : inspect lock tag (.app "APKE_Enc" [auth,key,body,ad,info]) = clear := by
  by_cases yes : lock (cls key) = true
  · exact protectedPayload _ _ _ _ _ yes clean
  change visible (fork (if lock ((model lock tag).eval key).1 then close _ else _) _) = _
  rw [payload,ite_eq_right yes,visible_fork,show visible ((model lock tag).eval body).2 = clear from safe,
    show visible ((model lock tag).eval ad).2 = clear from clean]
  funext p
  cases p with
  | nil => rfl
  | cons s p => cases s <;> rfl

theorem openClear {lock tag} (ct key : M) (publicKey : lock (cls (pk key)) = false) (clean : inspect lock tag ct = clear) :
    inspect lock tag (.app "APKE_Dec_Adversary" [ct,key]) = clear := by
  change visible (if lock (MsgE.applySym "pk" [((model lock tag).eval key).1]) then unlock _ else project false _) = _
  have pubEq : MsgE.applySym "pk" [cls key] = cls (pk key) := (Msg.cls_app "pk" [key]).symm
  rw [payload,pubEq,publicKey,ite_eq_right (by decide : ¬false = true)]
  exact congrArg (fun x : Bits => fun p => x (false :: p)) clean

end SecureDrop.SubmissionSeal
