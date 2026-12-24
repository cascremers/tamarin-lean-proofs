import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundRewrite
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.Replay.Kernel

namespace GDH_executable2_executable3_executable4_executable5_secure.Run
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

abbrev T := GDH_executable2_executable3_executable4_executable5_secure.deep
abbrev E := T.sig.equations
abbrev V := Value T.sig
abbrev A := Application T
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

def rep : Representatives E :=
  (RootReducer.powers
    (GroundAC.extend (GroundAC.extend (RootReducer.sourceRules [E[8]] (by decide))
      "union" (by decide +kernel) (by decide +kernel) 8 GroundAC.ordered)
      "mult" (by decide +kernel) (by decide +kernel) 8 GroundAC.ordered)
    (by decide +kernel)).representatives

def pair (x y : V) : V := .app "pair" [x,y] rfl
def mult (x y : V) : V := .app "mult" [x,y] rfl
def plus (x y : V) : V := .app "union" [x,y] rfl
def unit : V := .app "one" [] rfl
def first : V := .pub "1"
def gid : V := .pub "GG"
def other : V := .pub "HHH"
def actor (i : Nat) := (["", "Alice001", "Alice0002", "Alice00003", "Alice000004",
  "Alice0000005", "Alice00000006"][i]?).getD "Bob"

def idx : Nat → V
  | 0 | 1 => first
  | n+2 => plus (idx (n+1)) first

def product : List Nat → V
  | [] => unit
  | [i] => .fresh i
  | i :: is => mult (.fresh i) (product is)

def key : V := .app "exp" [.pub "g", product [1,2,3,4,5,6]] rfl

def makePair (x y : V) : A := construct T "pair" [x,y] rfl
def makeIndex (i : Nat) : A := construct T "union" [idx i,first] rfl

def request (tag : String) (group x : V) : List A :=
  [makePair group x, makePair (.pub tag) (pair group x),
   send T (pair (.pub tag) (pair group x))]

def createGroup (g : String) : List A :=
  request "CreateGroup" (.pub g) (idx 6) ++
  [GroundBindings.protocolStep T 1 (by decide)
    { messages := [("k", idx 6)], publicNames := [("gid",g)] }]

def start (g : String) (i n : Nat) : List A :=
  [publicName T (actor n), makePair (idx i) (.pub (actor n))] ++
  request "StartParticipant" (.pub g) (pair (idx i) (.pub (actor n))) ++
  [fresh T n, GroundBindings.protocolStep T 2 (by decide)
    { messages := [("k", idx 6), ("i",idx i)], publicNames := [("gid",g), ("A",actor n)],
      fresh := [("esk",n)] }]

def sendFirst : List A :=
  [makePair (.pub "SendFirst") gid, send T (pair (.pub "SendFirst") gid),
   GroundBindings.protocolStep T 3 (by decide)
    { publicNames := [("gid","GG"),("A",actor 1)], fresh := [("esk",1)] }]

def recv (i j : Nat) : List A :=
  let pos := idx i
  let prev := idx (i-1)
  let y := product (((List.range i).drop 1).erase j)
  [makePair pos (idx j)] ++ request "RecvOthers" gid (pair pos (idx j)) ++
  [GroundBindings.protocolStep T 4 (by decide)
    { messages := [("i",pos),("j",idx j),("l",prev),("y",y)],
      publicNames := [("gid","GG"),("A",actor i),("B",actor (i-1))], fresh := [("esk",i)] }]

def advance (i : Nat) : List A :=
  request "RecvRoundkey" gid (idx i) ++
  [GroundBindings.protocolStep T 5 (by decide)
    { messages := [("i",idx i),("k",idx 6),("l",idx (i-1)),("y",product ((List.range i).drop 1))],
      publicNames := [("gid","GG"),("A",actor i),("B",actor (i-1))], fresh := [("esk",i)] }]

def accept (i : Nat) : List A :=
  request "Accept" gid (idx i) ++
  [GroundBindings.protocolStep T 7 (by decide)
    { messages := [("i",idx i),("k",idx 6),("y",product ([1,2,3,4,5,6].erase i))],
      publicNames := [("gid","GG"),("A",actor i),("B",actor 6)], fresh := [("esk",i)] }]

/-- Six participants suffice for five ordinary Accept actions. Only the sixth
participant has to forward the five partial keys without accepting. A second
group supplies a fresh exponent independent of those six. -/
def steps : List A :=
  ["1","GG","HHH","CreateGroup","StartParticipant","SendFirst","RecvRoundkey",
    "RecvOthers","Accept"].map (publicName T) ++
  [1,2,3,4,5].map makeIndex ++ createGroup "HHH" ++ start "HHH" 1 7 ++
  createGroup "GG" ++ [1,2,3,4,5,6].flatMap (fun i => start "GG" i i) ++ sendFirst ++
  [2,3,4,5].flatMap (fun i => advance i ++ ((List.range i).drop 1).flatMap (recv i)) ++
  [1,2,3,4,5].flatMap (recv 6) ++ [1,2,3,4,5].flatMap accept

/-- A natural-valued observation at every sequence of pair projections.
Union adds lengths, so it cannot shrink an index. -/
abbrev Paths := List Bool → Nat
def fork (x y : Paths) : Paths
  | [] => 1000 * x [] + y []
  | false :: p => x p
  | true :: p => y p

def measure : EquationModel FV PV Paths where
  fresh n := fun _ => n
  pub p := fun _ => p.size
  app f xs := match f.text, xs with
    | "pair", [x,y] => fork x y
    | "fst", [x] => fun p => x (false :: p)
    | "snd", [x] => fun p => x (true :: p)
    | "mult", [x,y] => fun p => x p ^^^ y p
    | "inv", [x] | "te", [x] | "te_inv", [x] | "exp", [x,_] => x
    | "union", [x,y] => fun p => x p + y p
    | _, _ => fun _ => 0

theorem measure_ok : measure.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rfl
  · funext p
    exact (Nat.add_assoc (measure.eval (σ 0) p) (measure.eval (σ 1) p) (measure.eval (σ 2) p)).symm
  · funext p
    exact Nat.add_comm (measure.eval (σ 0) p) (measure.eval (σ 1) p)
  · funext p
    exact (Nat.xor_assoc (measure.eval (σ 0) p) (measure.eval (σ 1) p) (measure.eval (σ 2) p)).symm
  · funext p
    exact Nat.xor_comm (measure.eval (σ 0) p) (measure.eval (σ 1) p)
  · funext p
    exact Nat.xor_zero (measure.eval (σ 0) p)
  · funext p
    exact Nat.xor_self (measure.eval (σ 0) p)

def size (m : Message) := measure.eval m []

theorem size_eq {x y : Message} (h : EqE E x y) : size x = size y :=
  congrFun (measure.sound measure_ok h) []

def tr := actionsTrace steps

theorem valid : IsTrace T.sig T.protocolAndDeductionRules tr :=
  isTraceWith_distinctFresh (rep := rep) (as := steps) (by decide +kernel) (by decide +kernel)
    (fun h => size_eq (Msg.cls_eq_iff.mp h))

def data (name : String) : List (Nat × List Nat) :=
  (rows steps name).map fun row => (row.1, row.2.map size)

theorem data_of_occurs {name : String} {xs : List Message} {q : Rat}
    (h : tr.actionOccursAt ⟨name, false, xs.map cls⟩ q) :
    ∃ i : Nat, (i, xs.map size) ∈ data name ∧ q = (i : Rat) := by
  obtain ⟨row, mem, time, eq⟩ := row_of_occurs (steps := steps) h
  refine ⟨row.1, List.mem_map.mpr ⟨row, mem, ?_⟩, time⟩
  change row.2.map cls = xs.map cls at eq
  have e := congrArg (List.map (fun v => measure.onClass measure_ok v [])) eq
  rw [List.map_map, List.map_map] at e
  exact Prod.ext rfl e

private theorem uniqueCheck :
    (data "Uniq").all (fun a => (data "Uniq").all fun b =>
      a.2 != b.2 || a.1 == b.1) = true := by decide +kernel

private def increasing (row : Nat × List Nat) : Bool :=
  match row.2 with
  | [x,y] => x < y
  | _ => false

private theorem lessCheck : (data "Less").all increasing = true := by decide +kernel
private theorem neqCheck : (data "InEq").all (fun row => match row.2 with
    | [x,y] => x != y | _ => false) = true := by decide +kernel

private theorem less {x y : Message} {q : Rat}
    (seen : tr.actionOccursAt ⟨"Less", false, [cls x, cls y]⟩ q) : size x < size y := by
  obtain ⟨i,hi,_⟩ := data_of_occurs (xs := [x,y]) seen
  exact of_decide_eq_true (List.all_eq_true.mp lessCheck _ hi)

theorem admissible : T.IsAdmissibleTrace tr := by
  refine ⟨valid, ?_⟩
  intro r hr θ sorted
  change r ∈ [T.restrictions[0], T.restrictions[1], T.restrictions[2], T.restrictions[3]] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · intro x _ i j h
    obtain ⟨a,ha,ta⟩ := data_of_occurs (xs := [x]) h.1
    obtain ⟨b,hb,tb⟩ := data_of_occurs (xs := [x]) h.2
    have eq := List.all_eq_true.mp (List.all_eq_true.mp uniqueCheck _ ha) _ hb
    change ([size x] != [size x] || a == b) = true at eq
    simp at eq
    exact ta.trans ((congrArg (fun n : Nat => (n : Rat)) eq).trans tb.symm)
  · rintro ⟨x, _, i, seen⟩
    exact Nat.lt_irrefl _ (less (x := x) (y := x) seen)
  · rintro ⟨x, _, y, _, i, seen⟩
    have h : size x + size y < size x := less (x := .app "union" [x,y]) (y := x) seen
    omega
  · rintro ⟨x, _, i, seen⟩
    obtain ⟨a,ha,_⟩ := data_of_occurs (xs := [x,x]) seen
    have h := List.all_eq_true.mp neqCheck _ ha
    change (size x != size x) = true at h
    simp at h

end GDH_executable2_executable3_executable4_executable5_secure.Run
