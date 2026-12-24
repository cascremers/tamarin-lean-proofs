import Distribution.examples.csf26_ac.toy_voting_system.toy_voting_system_not_diff.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundRewrite
import TamarinDyLean.ProtocolProofs.EquationModel

namespace toyVotingSystem
open Tamarin.Semantics GroundExecution
namespace Run

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

abbrev T := toyVotingSystem.deep
abbrev E := T.sig.equations
abbrev V := Value T.sig
abbrev A := Application T

/-- Pair projections read a path. Encryption and decryption both preserve
    the first argument so the observation respects the decryption laws. -/
abbrev Paths := List Bool → Nat
def fork (x y : Paths) : Paths
  | [] => 0
  | false :: p => x p
  | true :: p => y p

def labels : EquationModel FV PV Paths where
  fresh n := fun _ => n
  pub _ := fun _ => 0
  app f xs := match f.text, xs with
    | "pair", [x,y] => fork x y
    | "fst", [x] => fun p => x (false :: p)
    | "snd", [x] => fun p => x (true :: p)
    | "enc", [x,_,_] | "reenc", [x,_,_] | "dec", [x,_] | "pdec", [x,_]
    | "comb", [x,_] | "transform", [x] => x
    | _, _ => fun _ => 0

theorem labels_ok : labels.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def rep : Representatives E :=
  (RootReducer.sourceRules [E[4]] (by decide +kernel)).representatives

def pair (x y : V) : V := .app "pair" [x,y] rfl
def plus (x y : V) : V := .app "union" [x,y] rfl
def key : V := .app "add" [.fresh 1,.fresh 2] rfl
def pk : V := .app "pk" [key] rfl
def va : V := .pub "B"
def vb : V := .pub "A"
def cipher (v r : V) : V := .app "enc" [v,pk,r] rfl
def signed (x : V) (n : Nat) := pair x (.app "sign" [x,.fresh n] rfl)
def a := cipher va (.fresh 5)
def b := cipher vb (.fresh 6)
def ar := signed a 3
def br := signed b 4
def ra : V := .app "radd" [.fresh 5,.fresh 7] rfl
def rb : V := .app "radd" [.fresh 6,.fresh 8] rfl
def x := cipher va ra
def y := cipher vb rb
def mix := plus x y
def partials (n : Nat) := plus (.app "pdec" [x,.fresh n] rfl) (.app "pdec" [y,.fresh n] rfl)

def channel (sender recipient : String) (data : V) : List A :=
  let names : GroundBindings T.sig := {messages := [("A",.pub sender),("B",.pub recipient),("m",data)]}
  [GroundBindings.protocolStep T 4 (by decide) names,
   publicName T recipient,send T (.pub recipient),GroundBindings.protocolStep T 5 (by decide) names]

def authorityStep (n : Nat) (hn : 8 + n < T.rules.length) : A :=
  GroundBindings.protocolStep T (8+n) hn
    {messages := [("sk" ++ toString n,.fresh n),("Amix",x),("Bmix",y)]}

def run : List A :=
  [1,2,3,4,5,6,7,8].map (fresh T) ++
  [GroundBindings.protocolStep T 0 (by decide) {fresh := [("k1",1),("k2",2)]},
   GroundBindings.protocolStep T 1 (by decide) {fresh := [("k",3)]},
   GroundBindings.protocolStep T 2 (by decide) {fresh := [("k",4)]},
   GroundBindings.protocolStep T 6 (by decide)
     {messages := [("authorityk",key)], fresh := [("k",3),("r1",5)]},
   GroundBindings.protocolStep T 7 (by decide)
     {messages := [("authorityk",key)], fresh := [("k",4),("r1",6)]},
   observe T ar,observe T br,construct T "pair" [ar,br] rfl,send T (pair ar br),
   GroundBindings.protocolStep T 8 (by decide)
     {messages := [("kA",.fresh 3),("kB",.fresh 4),("authorityk",key),("voteA",a),("voteB",b)],
      fresh := [("r11",7),("r12",8)]}] ++
  channel "Mixnet" "AuthK1" mix ++ [authorityStep 1 (by decide)] ++
  channel "Mixnet" "AuthK2" mix ++ [authorityStep 2 (by decide)] ++
  channel "AuthK1" "AuthFinal" (partials 1) ++
  channel "AuthK2" "AuthFinal" (partials 2) ++
  [GroundBindings.protocolStep T 11 (by decide)
    {messages := [("k1",.fresh 1),("k2",.fresh 2),("voteA",va),("voteB",vb),("rA",ra),("rB",rb)]}]

theorem admissible : T.IsAdmissibleTrace (actionsTrace run) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) (by decide +kernel) (by decide +kernel) ?_, ?_⟩
  · intro i j eq
    exact congrFun (labels.sound labels_ok (Msg.cls_eq_iff.mp eq)) []
  · simp [Theory.Admits,T,deep]

end Run
open Run

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Both ballots traverse the mixnet and each partial authority. -/
theorem exec_proof : exec := by
  refine ⟨_,admissible,?_⟩
  intro θ _
  refine ⟨va.term,va.built,vb.term,vb.built,pk.term,pk.built,
    .fresh 5,Msg.Built.fresh _,.fresh 7,Msg.Built.fresh _,.fresh 6,Msg.Built.fresh _,.fresh 8,Msg.Built.fresh _,
    .fresh 3,Msg.Built.fresh _,.fresh 4,Msg.Built.fresh _,.fresh 1,Msg.Built.fresh _,.fresh 2,Msg.Built.fresh _,
    12,13,18,23,28,37,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hasAction_sound (rep := rep) (as := run) (i := 11) (name := "VoterA") (args := [ar.term]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) (as := run) (i := 12) (name := "VoterB") (args := [br.term]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) (as := run) (i := 17) (name := "Mixnet") (args := [mix.term]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) (as := run) (i := 22) (name := "PartialDec1") (args := [(partials 1).term]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) (as := run) (i := 27) (name := "PartialDec2") (args := [(partials 2).term]) (by decide +kernel)
  · exact hasAction_sound (rep := rep) (as := run) (i := 36) (name := "Final") (args := [(plus va vb).term]) (by decide +kernel)
  all_goals simp (config := {decide := true}) [Sat,Valuation.updTime]

end toyVotingSystem
