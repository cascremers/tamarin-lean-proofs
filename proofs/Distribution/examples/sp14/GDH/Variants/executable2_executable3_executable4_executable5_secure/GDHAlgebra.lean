import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHRun
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace GDH_executable2_executable3_executable4_executable5_secure.Algebra
open Tamarin.Semantics Run
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev F := GFact FV PV E
abbrev R := T.rules

def one := cls unit.term
def times (a b : Q) : Q := MsgE.applySym "mult" [a,b]
def inv (a : Q) : Q := MsgE.applySym "inv" [a]
def next (a : Q) : Q := MsgE.applySym "union" [a,cls first.term]
def power (a : Q) : Q := MsgE.applySym "exp" [cls (.pub "g".toUTF8),a]

theorem times_cls (x y : M) : cls (.app "mult" [x,y]) = times (cls x) (cls y) :=
  Msg.cls_app _ _
theorem inv_cls (x : M) : cls (.app "inv" [x]) = inv (cls x) := Msg.cls_app _ _
theorem power_cls (x : M) : cls (.app "exp" [.pub "g".toUTF8,x]) = power (cls x) :=
  Msg.cls_app _ _
theorem next_cls (x : M) : cls (.app "union" [x,first.term]) = next (cls x) :=
  Msg.cls_app _ _

theorem times_assoc (a b c : Q) : times a (times b c) = times (times a b) c := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  change times (cls x) (times (cls y) (cls z)) = times (times (cls x) (cls y)) (cls z)
  simp only [← times_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide))
    (fun i => match i with | 0 => x | 1 => y | _ => z))

theorem times_comm (a b : Q) : times a b = times b a := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  change times (cls x) (cls y) = times (cls y) (cls x)
  simp only [← times_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 6) (by decide))
    (fun i => if i = 0 then x else y))

theorem times_one (a : Q) : times a one = a := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  change times (cls x) (cls unit.term) = cls x
  rw [← times_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 9) (by decide)) (fun _ => x))

theorem times_inv (a : Q) : times a (inv a) = one := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  change times (cls x) (inv (cls x)) = one
  rw [← inv_cls, ← times_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 10) (by decide)) (fun _ => x))

theorem pow_one : cls (.pub "g".toUTF8) = power one := by
  rw [one, ← power_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 8) (by decide))
    (fun _ : Nat => (.pub "g".toUTF8 : M))).symm

theorem nested (x y : M) :
    cls (.app "exp" [.app "exp" [.pub "g".toUTF8,x],y]) = power (times (cls x) (cls y)) := by
  rw [← times_cls, ← power_cls]
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 7) (by decide))
    (fun i => match i with | 0 => .pub "g".toUTF8 | 1 => x | _ => y))

/-- Along each path through pairs, retain a flag for a marked base, its
accumulated exponent, and the total signed degree of fresh factors. The
neutral base never sets the flag. The first coordinate of the model carries
the original class so the exponent accumulator sees even non-atomic exponents. -/
abbrev View := List Bool → Bool × Q × Int
def zero : View := fun _ => (false,one,0)
def combine (a b : View) : View := fun p =>
  ((a p).1 ^^ (b p).1, times (a p).2.1 (b p).2.1, (a p).2.2 + (b p).2.2)
def negate (a : View) : View := fun p => ((a p).1, inv (a p).2.1, -(a p).2.2)
def raise (a : View) (x : Q) : View := fun p =>
  ((a p).1, if (a p).1 then times (a p).2.1 x else (a p).2.1, (a p).2.2)
def branch (a b : View) : View
  | [] => zero []
  | false :: p => a p
  | true :: p => b p

def obs : EquationModel FV PV (Q × View) where
  fresh n := (cls (.fresh n),fun _ => (false,one,1))
  pub p := (cls (.pub p),fun _ => (true,one,0))
  app f xs := (MsgE.applySym f (xs.map Prod.fst),
    match f.text, xs with
    | "pair", [a,b] => branch a.2 b.2
    | "fst", [a] => fun p => a.2 (false :: p)
    | "snd", [a] => fun p => a.2 (true :: p)
    | "te", [a] | "te_inv", [a] => a.2
    | "mult", [a,b] => combine a.2 b.2
    | "inv", [a] => negate a.2
    | "exp", [a,b] => raise a.2 b.1
    | _, _ => zero)

theorem obs_cls (x : M) : (obs.eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    unfold cls at *
    rw [Msg.cls_app]
    change MsgE.applySym f ((obs.evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem obs_ok : obs.Respects E := by
  intro e he σ
  refine Prod.ext ?_ ?_
  · rw [obs_cls, obs_cls]
    exact Msg.cls_eq_iff.mpr (EqE.inst he σ)
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  let a := (obs.eval (σ 0)).2
  let b := (obs.eval (σ 1)).2
  let c := (obs.eval (σ 2)).2
  let x := (obs.eval (σ 1)).1
  let y := (obs.eval (σ 2)).1
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  · change combine a (combine b c) = combine (combine a b) c
    funext p
    simp only [combine, Bool.xor_assoc, times_assoc, Int.add_assoc]
  · change combine a b = combine b a
    funext p
    simp only [combine, Bool.xor_comm, times_comm, Int.add_comm]
  · change raise (raise a x) y = raise a (times x y)
    funext p
    cases h : (a p).1 <;> simp [raise,h,times_assoc]
  · change raise a (MsgE.applySym "one" []) = a
    have hu : MsgE.applySym "one" [] = one := (Msg.cls_app _ []).symm
    rw [hu]
    funext p
    simp [raise,times_one]
  · change combine a zero = a
    funext p
    simp [combine,zero,times_one]
  · change combine a (negate a) = zero
    funext p
    simp [combine,negate,zero,times_inv]
    omega

def degree (x : Q) : Int := ((obs.onClass obs_ok x).2 []).2.2

theorem degree_times (x y : Q) : degree (times x y) = degree x + degree y := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep y
  change degree (times (cls a) (cls b)) = _
  rw [← times_cls]
  rfl

theorem exponent (x : Q) : ((obs.onClass obs_ok (power x)).2 []).2.1 = x := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  change ((obs.onClass obs_ok (power (cls a))).2 []).2.1 = cls a
  rw [← power_cls]
  change times one (obs.eval a).1 = cls a
  rw [obs_cls, times_comm, times_one]

theorem power_inj {x y : Q} (h : power x = power y) : x = y :=
  (exponent x).symm.trans ((congrArg (fun z => ((obs.onClass obs_ok z).2 []).2.1) h).trans (exponent y))

def pairQ (a b : Q) : Q := MsgE.applySym "pair" [a,b]
theorem pair_cls (a b : M) : cls (.app "pair" [a,b]) = pairQ (cls a) (cls b) :=
  Msg.cls_app _ _

theorem parts {a b c d : Q} (h : pairQ a b = pairQ c d) : a = c ∧ b = d := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  obtain ⟨w,rfl⟩ := Quotient.exists_rep d
  change pairQ (cls x) (cls y) = pairQ (cls z) (cls w) at h
  rw [← pair_cls,← pair_cls] at h
  exact pairClassParts (E := E) (by decide) (by decide) h

def round : Nat → Q
  | 0 => cls first.term
  | n+1 => next (round n)

theorem index_size (n : Nat) : measure.onClass measure_ok (round n) [] = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [round]
    obtain ⟨x,hx⟩ := Quotient.exists_rep (round n)
    change cls x = round n at hx
    rw [← hx] at ih
    rw [← hx, ← next_cls]
    exact congrArg Nat.succ ih

theorem round_inj {i j : Nat} (h : round i = round j) : i = j := by
  have eq := congrArg (fun q => measure.onClass measure_ok q []) h
  rw [index_size,index_size] at eq
  exact Nat.succ.inj eq

end
end GDH_executable2_executable3_executable4_executable5_secure.Algebra
