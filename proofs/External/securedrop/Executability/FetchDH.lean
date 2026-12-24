import External.securedrop.Executability.ChallengeProtection
import TamarinDyLean.ProtocolProofs.DHProjection
import TamarinDyLean.ProtocolProofs.TupleTags

namespace SecureDrop.FetchDH
open Tamarin.Semantics GroundExecution Exposure CipherFields
open DHObservation (View Sample Public zero atom publicName)
set_option maxHeartbeats 2400000

export DHProjection (visible clear_iff Shape)
open DHProjection

def shape (f : FunctionSymbolName) : Shape := match f.text with
  | "pair" => .fork (.arg 0) (.arg 1)
  | "fst" => .proj false (.arg 0)
  | "snd" => .proj true (.arg 0)
  | "APKE_Enc" => .fork (.arg 2) (.arg 3)
  | "APKE_AD" => .proj true (.arg 0)
  | "APKE_Dec_Adversary" => .proj false (.arg 0)
  | "PKE_Enc" => .arg 1
  | "PKE_Dec_Adversary" | "senc" | "sdec" => .arg 0
  | _ => .blank

noncomputable def fetchTag (arg : C) : Bool := by
  classical
  exact decide (MsgE.applySym "fst" [arg] = cls (lit "fetch"))

def digest (fetch : Bool) (x : View) : View := fun _ =>
  (if fetch then (x [true]).1 else 0,fun _ => (x [true]).2 0)

noncomputable def op (f : FunctionSymbolName) (xs : List (C × View)) : View :=
  match f.text,xs with
  | "kdf",[a] => digest (fetchTag a.1) a.2
  | "exp",[a,b] => DHObservation.power a.2 b.2
  | "mult",[a,b] => DHObservation.mul a.2 b.2
  | "inv",[a] => DHObservation.inv a.2
  | _,_ => (shape f).run (xs.map Prod.snd)

noncomputable def model (chosen : Nat → Bool) : EquationModel FV PV (C × View) where
  fresh n := (cls (.fresh n),atom (chosen n))
  pub s := (cls (.pub s),publicName)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),op f xs)

theorem payload (chosen : Nat → Bool) (x : M) : ((model chosen).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((model chosen).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem laws (chosen : Nat → Bool) : (model chosen).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8]] ++ dhBasis at he
    simp only [dhBasis,acEqs,dhIdentities,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact DHObservation.mulAssoc ..
    · exact DHObservation.mulComm ..
    · exact DHObservation.powerPower ..
    · exact DHObservation.powerZero ..
    · exact DHObservation.mulZero ..
    · exact DHObservation.mulInv ..
    · rfl

def ops (f : FunctionSymbolName) : Option ArgumentView :=
  if f.text ∈ ["kdf","exp","mult","inv"] then none else some (shape f).syntax

noncomputable abbrev view (chosen : Nat → Bool) (x : C) := ((model chosen).onClass (laws chosen) x).2
noncomputable def observer (chosen : Nat → Bool) : OpaqueFlow.Observer E ops where
  view x := visible (view chosen x)
  literal _ := rfl
  ordinary f xs o h := by
    unfold ops at h
    split at h
    · contradiction
    · rename_i ordinary
      obtain rfl := Option.some.inj h
      have fallback (ys : List (C × View)) : op f ys = (shape f).run (ys.map Prod.snd) := by
        unfold op
        split <;> first | rfl | simp_all
      change visible (op f ((model chosen).evalList xs)) = _
      rw [fallback,Shape.sound,EquationModel.evalList_eq_map,List.map_map,List.map_map]
      rfl

theorem digestPublic (b : Bool) {x : View} (h : Public x) : Public (digest b x) := by
  intro p
  exact ⟨by simp [digest,(h [true]).1],(h [true]).2⟩


abbrev derive (s : String) (m : M) : M := .app "kdf" [pair (lit s) m]
abbrev dh := FetchOrigin.dh
abbrev power := FetchOrigin.power

theorem kdfView (chosen : Nat → Bool) (x : M) :
    view chosen (cls (.app "kdf" [x])) = digest (fetchTag (cls x)) (view chosen (cls x)) := by
  change digest (fetchTag ((model chosen).eval x).1) _ = _
  rw [payload]
  rfl

theorem isFetch (s : String) (x : M) : fetchTag (cls (pair (lit s) x)) = decide (s = "fetch") := by
  classical
  unfold fetchTag
  rw [TupleTags.left_pair (by decide +kernel)]
  have iff : cls (lit s) = cls (lit "fetch") ↔ s = "fetch" := by
    constructor
    · intro eq
      have raw := TamarinDyLean.freeMessage_injective SourceKeys.signature (by decide +kernel) (a := lit s) (b := lit "fetch") rfl rfl eq
      exact String.toByteArray_inj.mp (Term.pub.inj raw)
    · rintro rfl
      rfl
  simp only [iff]

theorem derivedAtom (chosen : Nat → Bool) (s : String) (n : Nat) :
    view chosen (cls (derive s (.fresh n))) = atom (decide (s = "fetch") && chosen n) := by
  rw [show view chosen (cls (derive s (.fresh n))) = _ from kdfView chosen (pair (lit s) (.fresh n)),isFetch]
  change (fun _ => (if decide (s = "fetch") then (atom (chosen n) []).1 else 0,fun _ => (atom (chosen n) []).2 0)) = _
  cases decide (s = "fetch") <;> cases chosen n <;> rfl

theorem powerView (chosen : Nat → Bool) (base exponent : M) :
    view chosen (cls (dh base exponent)) = DHObservation.power (view chosen (cls base)) (view chosen (cls exponent)) := rfl

theorem share {chosen : Nat → Bool} {x : M} {b : Bool} (one : view chosen (cls x) = atom b) :
    visible (view chosen (cls (power x))) = clear := by
  apply (clear_iff _).mpr
  change Public (DHObservation.power publicName (view chosen (cls x)))
  rw [one]
  exact DHObservation.sharePublic b

theorem publicPower {chosen : Nat → Bool} {x y : M} (base : visible (view chosen (cls x)) = clear)
    (exponent : visible (view chosen (cls y)) = clear) : visible (view chosen (cls (dh x y))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "exp" [view chosen (cls x),view chosen (cls y)]
  simpa using And.intro ((clear_iff _).mp base) ((clear_iff _).mp exponent)

theorem publicMul {chosen : Nat → Bool} {x y : M} (a : visible (view chosen (cls x)) = clear)
    (b : visible (view chosen (cls y)) = clear) : visible (view chosen (cls (.app "mult" [x,y]))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "mult" [view chosen (cls x),view chosen (cls y)]
  simpa using And.intro ((clear_iff _).mp a) ((clear_iff _).mp b)

theorem publicInv {chosen : Nat → Bool} {x : M} (a : visible (view chosen (cls x)) = clear) :
    visible (view chosen (cls (.app "inv" [x]))) = clear := by
  apply (clear_iff _).mpr
  apply DHObservation.publicOperation "inv" [view chosen (cls x)]
  simpa using (clear_iff _).mp a

theorem publicDigest {chosen : Nat → Bool} {x : M} (a : visible (view chosen (cls x)) = clear) :
    visible (view chosen (cls (.app "kdf" [x]))) = clear := by
  rw [kdfView]
  exact (clear_iff _).mpr (digestPublic _ ((clear_iff _).mp a))

end SecureDrop.FetchDH
