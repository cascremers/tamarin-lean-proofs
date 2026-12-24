import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.ReplaySetup
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.LinearBudget
import TamarinDyLean.ProtocolProofs.UniqueProducer
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.ExposureFlow

/-! Names and message facts shared by the BLE pairing proofs: the theory's abbreviations,
the injectivity of its free constructors, and the commutation of Diffie-Hellman powers. -/

namespace BLE_SC_JW_NC_PE_OOB.Basics
open Tamarin.Semantics TupleTags

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev T := BLE_SC_JW_NC_PE_OOB.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fr (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev pv (σ : GSubst FV PV) (s : String) := σ ⟨s,.pub⟩

theorem sigOK : TamarinDyLean.SigOK T.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
    (TamarinDyLean.parts_of_report Replay.fragment).1

theorem distinctFree (a b : M) (ha : TamarinDyLean.freeMessage T.sig a = true)
    (hb : TamarinDyLean.freeMessage T.sig b = true) (different : a ≠ b) : cls a ≠ cls b :=
  fun eq => different (TamarinDyLean.freeMessage_injective sigOK (by decide) ha hb eq)

theorem litInj (a b : String) (h : cls (lit a) = cls (lit b)) : a = b := by
  apply String.toByteArray_inj.mp
  apply Classical.byContradiction
  intro ne
  exact distinctFree (lit a) (lit b) rfl rfl (fun eq => ne (Term.pub.inj eq)) h

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem fstPair (a b : M) : MsgE.applySym "fst" [cls (pair a b)] = cls a := left_pair (by decide +kernel) a b
theorem sndPair (a b : M) : MsgE.applySym "snd" [cls (pair a b)] = cls b := right_pair (by decide +kernel) a b

theorem col {a b : GFact FV PV E} (eq : a = b) (i : Nat) : a.args[i]? = b.args[i]? :=
  congrArg (fun f : GFact FV PV E => f.args[i]?) eq

theorem colEq {a b : GFact FV PV E} (eq : a = b) {i : Nat} {x y : Q} (hx : a.args[i]? = some x)
    (hy : b.args[i]? = some y) : x = y :=
  Option.some.inj (hx.symm.trans ((col eq i).trans hy))

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by
  decide +kernel

theorem appCongr (f : FunctionSymbolName) {xs ys : List M} (h : xs.map cls = ys.map cls) :
    cls (.app f xs) = cls (.app f ys) := by
  show Msg.cls E (.app f xs) = Msg.cls E (.app f ys)
  rw [Msg.cls_app f xs, Msg.cls_app f ys]
  exact congrArg _ h

theorem pairCongr {a b c d : M} (h1 : cls a = cls c) (h2 : cls b = cls d) : cls (pair a b) = cls (pair c d) :=
  pairClassCong h1 h2

/-- Equal classes of a free application with the same symbol have equal arguments. -/
theorem freeArg {f : String} {xs ys : List M} (free : TamarinDyLean.freeSym T.sig f = true)
    (dx : T.sig.hasSym f xs.length = true) (dy : T.sig.hasSym f ys.length = true)
    (same : cls (.app f xs) = cls (.app f ys)) (n : Nat) {a b : M} (ha : xs[n]? = some a) (hb : ys[n]? = some b)
    (ba : a.Built T.sig) (bb : b.Built T.sig) : cls a = cls b :=
  TamarinDyLean.free_application_argument sigOK free dx dy same n ha hb ba bb

/-- Two free applications with different symbols have different classes. -/
theorem freeHeads {f g : String} {xs ys : List M} (ff : TamarinDyLean.freeSym T.sig f = true)
    (fg : TamarinDyLean.freeSym T.sig g = true) (dx : T.sig.hasSym f xs.length = true)
    (dy : T.sig.hasSym g ys.length = true) (ne : f ≠ g) : cls (.app f xs) ≠ cls (.app g ys) :=
  fun same => ne (TamarinDyLean.free_application_fields sigOK ff fg dx dy same).1

theorem freshNe (n : FV) {f : String} (ff : TamarinDyLean.freeSym T.sig f = true) (xs : List M)
    (dx : T.sig.hasSym f xs.length = true) : cls (.fresh n) ≠ cls (.app f xs) :=
  TamarinDyLean.fresh_ne_constructor sigOK n ff xs dx

theorem pubNe (p : PV) {f : String} (ff : TamarinDyLean.freeSym T.sig f = true) (xs : List M)
    (dx : T.sig.hasSym f xs.length = true) : cls (.pub p) ≠ cls (.app f xs) :=
  TamarinDyLean.public_ne_constructor sigOK p ff xs dx

theorem built (σ : GSubst FV PV) (sorted : σ.RespectsSorts T.sig) (t : TheoryTerm)
    (declared : t.declared T.sig = true) : (t.inst σ).Built T.sig :=
  T.built_term (by intro h; contradiction) sorted t declared

/-- Diffie-Hellman powers of a base commute. -/
theorem powersCommute (g a b : M) :
    cls (.app "exp" [.app "exp" [g,a],b]) = cls (.app "exp" [.app "exp" [g,b],a]) := by
  have power : dhBasis[2] ∈ E := Signature.dhBasis_sub (sig := T.sig) rfl (List.getElem_mem ..)
  have comm : dhBasis[1] ∈ E := Signature.dhBasis_sub (sig := T.sig) rfl (List.getElem_mem ..)
  apply Msg.cls_eq_iff.mpr
  have first := EqE.inst power (fun i => if i = 0 then g else if i = 1 then a else b)
  have second := EqE.inst power (fun i => if i = 0 then g else if i = 1 then b else a)
  have swap := EqE.inst comm (fun i => if i = 0 then a else b)
  have inner := EqE.cong "exp" [g] [] swap
  exact first.trans (inner.trans second.symm)

end BLE_SC_JW_NC_PE_OOB.Basics
