import Distribution.examples.features.noise.secrecy_2_IK.ReplayModel
import TamarinDyLean.ProtocolProofs.DHObservation
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace secrecy_2_IK.Security
open Tamarin.Semantics DHObservation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev T := deep
abbrev E := T.sig.equations
abbrev R := T.protocolAndDeductionRules
abbrev allRules := R ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev pub (s : String) : M := .pub s.toUTF8
abbrev dh (x y : M) : M := .app "exp" [x,y]
abbrev share (x : M) := dh (pub "g") x
abbrev tuple (a b : M) : M := .app "pair" [a,b]
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev Valid (ex : Exe) := ex.Valid T.sig R
abbrev Fire (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired T ex i r σ
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev Seen (ex : Exe) (name : String) (x : C) := ∃ u, ex.trace.actionOccursAt (row name [x]) u
abbrev cleanFresh : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

/-- The linear fresh fact has been consumed in this execution. -/
def spent (ex : Exe) (x : C) : Prop :=
  ∃ (i : Nat) (hi : i < ex.seq.length), row "Fr" [x] ∈ ex.seq[i].1.premises

/-- Undisclosed honest keys and as-yet unallocated atoms count toward a
secret DH product. The second case allows a prefix to precede registration. -/
noncomputable def selected (ex : Exe) (n : FV) : Bool := by
  classical
  exact decide (((Execution.AllocatedAt ex "HonestPk" (cls (.fresh n)) ∧ ¬ Seen ex "RevealLtk" (cls (share (.fresh n)))) ∨
    (Execution.AllocatedAt ex "HonestEk" (cls (.fresh n)) ∧ ¬ Seen ex "RevealEk" (cls (share (.fresh n))))) ∨ ¬ spent ex (cls (.fresh n)))

def derive (x : View) : View := fun _ => (0,fun _ => marked x || (x [false]).2 0 || (x [true]).2 0)

/-- Hashes hide their contents. Key derivation retains the secrecy of either
component. In this interpretation AEAD and its decryption expose the payload. -/
def keyOp (f : FunctionSymbolName) (xs : List View) :=
  match f.text,xs with
  | "kdf1",[a] | "kdf2",[a] | "kdf3",[a] => derive a
  | "aead",[_,_,_,m] | "decrypt",[_,_,m] => m
  | _,_ => operation f xs

def algebra (sel : FV → Bool) : EquationModel FV PV View :=
  ⟨fun n => atom (sel n),fun _ => publicName,keyOp⟩

theorem sound (sel : FV → Bool) : (algebra sel).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact mulAssoc .. | exact mulComm .. | exact powerPower .. |
    exact powerZero .. | exact mulZero .. | exact mulInv ..

noncomputable abbrev view (ex : Exe) := (algebra (selected ex)).onClass (sound _)
noncomputable abbrev weight (ex : Exe) (m : M) := ((view ex (cls m)) []).1
noncomputable abbrev hidden (ex : Exe) (m : M) := marked (view ex (cls m)) = true
abbrev networkPublic (ex : Exe) (m : M) := Public (view ex (cls m))

theorem derivePublic {x : View} (ok : Public x) : Public (derive x) := by
  intro p
  exact ⟨rfl,by simp [derive,marked,(ok []).2,(ok [false]).2,(ok [true]).2]⟩

theorem shareIsPublic {x : M} (ex : Exe) (n : FV) (h : x = .fresh n) : networkPublic ex (share x) := by
  rw [h]; exact sharePublic _

theorem sharedHidden {ex} {x y : M} (a : weight ex x = 1) (b : weight ex y = 1) : hidden ex (dh (share x) y) := by
  change decide (0 + weight ex y + weight ex x = (2 : Fin 3)) = true
  rw [a,b]; decide

theorem deriveLeft {ex : Exe} (f : FunctionSymbolName) (isKdf : f = "kdf1" ∨ f = "kdf2") (a b : M)
    (h : hidden ex a) : hidden ex (.app f [tuple a b]) := by
  rcases isKdf with rfl | rfl
  all_goals change (_ || marked (view ex (cls a)) || _) = true; simp only [h,Bool.or_true,Bool.true_or]

theorem deriveRight {ex : Exe} (f : FunctionSymbolName) (isKdf : f = "kdf1" ∨ f = "kdf2") (a b : M)
    (h : hidden ex b) : hidden ex (.app f [tuple a b]) := by
  rcases isKdf with rfl | rfl
  all_goals change (_ || marked (view ex (cls b))) = true; simp only [h,Bool.or_true]

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) : a.args[i]? = b.args[i]? :=
  congrArg (fun f : GFact FV PV E => f.args[i]?) eq

end secrecy_2_IK.Security
