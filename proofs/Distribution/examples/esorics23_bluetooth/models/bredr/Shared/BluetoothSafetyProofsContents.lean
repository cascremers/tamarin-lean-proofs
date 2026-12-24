import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsOOBBredr
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.ExposureAlgebra

/-! Recover authenticated BR/EDR fields in the message quotient.

Keep the actual class of each message and observe an additional bit at
each pair projection. The bit identifies an application with a specified
key and payload. The comparison and key derivation aliases use the very
same observation as their defining SHA or HMAC expressions. -/

namespace Bluetooth.Contents
open Tamarin.Semantics Exposure
open Classical
noncomputable section

abbrev reference := BluetoothClassicPairing_SecOOBioSecOOBio.deep
abbrev E := reference.sig.equations
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev cls (x : M) := Msg.cls E x
abbrev literal (s : String) : M := .pub s.toUTF8
abbrev pair (a b : Q) : Q := MsgE.applySym "pair" [a,b]
abbrev V := Q × Bits

inductive Tag where
  | mac (key data : Q)
  | cipher (text key : Q)
  | digest (data : Q)
  | pub (x : PV)
  | fresh (x : FV)

def flag (P : Prop) : Bits := fun _ => decide P

def tagged (target : Tag) (f : FunctionSymbolName) (xs : List V) : Bits :=
  match f.text,xs with
  | "pair",[a,b] => branch a.2 b.2
  | "fst",[a] => fun p => a.2 (false::p)
  | "snd",[a] => fun p => a.2 (true::p)
  | "senc",[a,b] => branch a.2 (flag (target = .cipher a.1 b.1))
  | "sdec",[c,_] => fun p => c.2 (false::p)
  | "hmac_sha256",[k,m] => flag (target = .mac k.1 m.1)
  | "sha256",[m] => flag (target = .digest m.1)
  | "f1",[a,b,k,d] => flag (target = .mac k.1 (pair a.1 (pair b.1 d.1)))
  | "g",[a,b,c,d] => flag (target = .digest (pair c.1 (pair a.1 (pair b.1 d.1))))
  | "f2",[k,a,b,c,d,e] => flag (target = .mac k.1 (pair a.1 (pair b.1 (pair c.1 (pair d.1 e.1)))))
  | "f3",[k,a,b,c,d,e,g] =>
    flag (target = .mac k.1 (pair a.1 (pair b.1 (pair c.1 (pair d.1 (pair e.1 g.1))))))
  | "split1",[a] | "recover",[a,_] | "extract_e",[a] | "e",[_,_,a]
  | "exp",[a,_] | "inv",[a] => a.2
  | "mult",[a,b] | "xor",[a,b] => fun p => a.2 p ^^ b.2 p
  | _,_ => clear

def algebra (target : Tag) : EquationModel FV PV V :=
  ⟨fun n => (cls (.fresh n),flag (target = .fresh n)),
    fun p => (cls (.pub p),flag (target = .pub p)),
    fun f xs => (MsgE.applySym f (xs.map Prod.fst),tagged target f xs)⟩

mutual
theorem first (target : Tag) (x : M) : ((algebra target).eval x).1 = cls x := by
  cases x with
  | fresh | pub => rfl
  | var v => cases v
  | app f xs =>
    rw [EquationModel.eval,cls,Msg.cls_app]
    exact congrArg (MsgE.applySym f) (firstList target xs)
theorem firstList (target : Tag) (xs : List M) :
    ((algebra target).evalList xs).map Prod.fst = xs.map cls := by
  cases xs with
  | nil => rfl
  | cons a xs => simp only [EquationModel.evalList,List.map_cons,first target a,firstList target xs]
end

set_option maxHeartbeats 1500000 in
theorem sound (target : Tag) : (algebra target).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [first,first]
    exact Msg.cls_eq_iff.mpr (EqE.inst he σ)
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first
    | rfl
    | funext p; change xor _ (xor _ _) = xor (xor _ _) _; exact (Bool.xor_assoc ..).symm
    | funext p; change xor _ _ = xor _ _; exact Bool.xor_comm ..
    | funext p; change xor _ false = _; exact Bool.xor_false ..
    | funext p; change xor _ _ = false; exact Bool.xor_self ..

def bits (target : Tag) (x : Q) := ((algebra target).onClass (sound target) x).2

theorem onClass (target : Tag) (x : M) :
    (algebra target).eval x = (cls x,bits target (cls x)) :=
  Prod.ext (first target x) rfl

theorem app (target : Tag) (f : FunctionSymbolName) (xs : List M) :
    bits target (cls (.app f xs)) = tagged target f (xs.map (fun x => (cls x,bits target (cls x)))) := by
  change tagged target f ((algebra target).evalList xs) = _
  rw [EquationModel.evalList_eq_map]
  exact congrArg (tagged target f) (List.map_congr_left (fun x _ => onClass target x))

theorem pairParts {a b c d : Q} : pair a b = pair c d ↔ a = c ∧ b = d := by
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  refine Quotient.inductionOn c ?_
  intro z
  refine Quotient.inductionOn d ?_
  intro w
  have build (x y : M) : cls (.app "pair" [x,y]) = pair (cls x) (cls y) := Msg.cls_app _ _
  rw [← build,← build]
  exact ⟨pairClassParts (by decide +kernel) (by decide +kernel),fun h => pairClassCong h.1 h.2⟩

theorem flag_clear {P : Prop} : flag P = clear ↔ ¬P := by
  constructor
  · intro h
    exact of_decide_eq_false (congrFun h [])
  · intro h
    exact funext fun _ => decide_eq_false h

theorem sameTag {a b : Tag} (eq : ∀ t, flag (t = a) = flag (t = b)) : a = b :=
  of_decide_eq_true ((congrFun (eq a) []).symm.trans (decide_eq_true rfl))

theorem samePublic {a b : PV} (eq : cls (.pub a) = cls (.pub b)) : a = b :=
  Tag.pub.inj (sameTag (a := .pub a) (b := .pub b) (fun t => congrArg (bits t) eq))

theorem freshPublic (n : FV) (p : PV) : cls (.fresh n) ≠ cls (.pub p) := by
  intro eq
  have bad := sameTag (a := .fresh n) (b := .pub p) (fun t => congrArg (bits t) eq)
  contradiction

theorem tagEq {a b : M} {x y : Tag} (eq : cls a = cls b)
    (left : ∀ t, bits t (cls a) = flag (t = x))
    (right : ∀ t, bits t (cls b) = flag (t = y)) : x = y :=
  sameTag fun t => (left t).symm.trans ((congrArg (bits t) eq).trans (right t))

theorem f1 {a b c d u v w z : M}
    (eq : cls (.app "f1" [a,b,c,d]) = cls (.app "f1" [u,v,w,z])) :
    cls a = cls u ∧ cls b = cls v := by
  have e := tagEq (x := .mac (cls c) (pair (cls a) (pair (cls b) (cls d))))
    (y := .mac (cls w) (pair (cls u) (pair (cls v) (cls z)))) eq (fun t => app ..) (fun t => app ..)
  simp only [Tag.mac.injEq,pairParts] at e
  exact ⟨e.2.1,e.2.2.1⟩

theorem comparison {a b c d u v w z : M}
    (eq : cls (.app "g" [a,b,c,d]) = cls (.app "g" [u,v,w,z])) :
    cls a = cls u ∧ cls b = cls v ∧ cls c = cls w ∧ cls d = cls z := by
  have e := tagEq (x := .digest (pair (cls c) (pair (cls a) (pair (cls b) (cls d)))))
    (y := .digest (pair (cls w) (pair (cls u) (pair (cls v) (cls z))))) eq (fun t => app ..) (fun t => app ..)
  simp only [Tag.digest.injEq,pairParts] at e
  exact ⟨e.2.1,e.2.2.1,e.1,e.2.2.2⟩

theorem f2 {k a b c d e w p q r s t : M}
    (eq : cls (.app "f2" [k,a,b,c,d,e]) = cls (.app "f2" [w,p,q,r,s,t])) : cls k = cls w := by
  have h := tagEq
    (x := .mac (cls k) (pair (cls a) (pair (cls b) (pair (cls c) (pair (cls d) (cls e))))))
    (y := .mac (cls w) (pair (cls p) (pair (cls q) (pair (cls r) (pair (cls s) (cls t))))))
    eq (fun _ => app ..) (fun _ => app ..)
  exact (Tag.mac.inj h).1

end
end Bluetooth.Contents
