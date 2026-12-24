import Generated.SemanticResults.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA2b2ResponderTimelinessProofs
import Generated.SemanticResults.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.SapicGjmA2b2Proofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmCleanupCommands
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.IndexedBudget

run_cmd GjmCleanupCommands.algebra
run_cmd GjmCleanupCommands.budgeting

namespace GJMLocks.Fairness
open Tamarin.Semantics Response
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- This interpretation retains the constructors that distinguish an ordinary
signature from a private contract signature or an encrypted resolution request. -/
inductive View where
  | name (a : PV)
  | other
  | pair (a b : View)
  | key (a : View)
  | pk (a : View)
  | signed (m k : View)
  | encrypted (m recipient : View)
  | privateSig (m recipient : View)
  deriving DecidableEq

def see (fn : FunctionSymbolName) (xs : List View) : View :=
  match fn.text, xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sk", [a] => .key a
  | "pk", [a] => .pk a
  | "sign_u", [m,k] => .signed m k
  | "verify_u", [.signed m _,_] => m
  | "aenc_u", [m,k] => .encrypted m k
  | "pcs", [m,_,k] => .privateSig m k
  | "adec_u", [.encrypted m (.pk i),.key j]
  | "convertpcs", [.key j,.privateSig m (.pk i)] => if i = j then m else .other
  | _, _ => .other

def observation : EquationModel FV PV View := ⟨fun _ => .other,.name,see⟩
theorem sound : observation.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (change (if _ = _ then _ else _) = _; exact ite_eq_left rfl)

noncomputable abbrev inspect := observation.onClass sound
noncomputable abbrev obs (x : M) := inspect (Q x)
abbrev cst (s : String) : View := .name s.toUTF8

structure Parties where
  a : PV
  b : PV
  text : PV
  ttp : PV

abbrev terms (p : Parties) : M := Response.pair (.pub p.a) (Response.pair (.pub p.b)
  (Response.pair (.pub p.text) (Response.pair (lit "TTP") (.pub p.ttp))))
abbrev scope (p : Parties) : View := .pair (.name p.a) (.pair (.name p.b)
  (.pair (.name p.text) (.pair (cst "TTP") (.name p.ttp))))
abbrev Matches (p : Parties) (a b text ttp : View) := a = .name p.a ∧ b = .name p.b ∧
  text = .name p.text ∧ ttp = .name p.ttp

inductive Phase where | startA | startB | plainA | plainB | abort deriving DecidableEq, BEq
def signer (p : Parties) : Phase → View
  | .startA | .plainA => .name p.a
  | .startB | .plainB => .name p.b
  | .abort => .pair (cst "TTP") (.name p.ttp)
def body (p : Parties) : Phase → View
  | .startA | .plainA => .pair (scope p) (cst "1")
  | .startB | .plainB => .pair (scope p) (cst "2")
  | .abort => .signed (.pair (scope p) (.pair (.name p.a) (.pair (.name p.b) (cst "abort")))) (.key (cst "A"))

def isTTP : View → Bool
  | .pair (.name tag) _ => tag == "TTP".toUTF8
  | _ => false
def closedToTTP : View → Bool
  | .pk i => isTTP i
  | _ => false
def opaqueKey (phase : Phase) (k : View) :=
  match phase with
  | .plainA | .plainB => closedToTTP k
  | _ => false

def Safe (p : Parties) (phase : Phase) : View → Prop
  | .pair a b => Safe p phase a ∧ Safe p phase b
  | .key id => isTTP id = false ∧ id ≠ signer p phase
  | .signed m k => Safe p phase m ∧ ¬ (m = body p phase ∧ k = .key (signer p phase))
  | .encrypted m k | .privateSig m k => opaqueKey phase k = true ∨ Safe p phase m
  | _ => True

theorem signSafe {p phase m k} (hm : Safe p phase m) (hk : Safe p phase k) : Safe p phase (.signed m k) := by
  refine ⟨hm,?_⟩
  rintro ⟨_,rfl⟩
  exact hk.2 rfl

theorem convertSafe {p phase k m} (key : Safe p phase k) (packet : Safe p phase m) :
    Safe p phase (see "convertpcs" [k,m]) := by
  cases k <;> try exact True.intro
  case key j =>
    cases m <;> try exact True.intro
    case privateSig a dest =>
      cases dest <;> try exact True.intro
      case pk i =>
        change Safe p phase (if i = j then a else .other)
        split
        · rename_i eq; subst j
          exact packet.resolve_left (by cases phase <;> simp [opaqueKey,closedToTTP,key.1])
        · trivial

theorem decryptSafe {p phase m k} (packet : Safe p phase m) (key : Safe p phase k) :
    Safe p phase (see "adec_u" [m,k]) := by
  cases m <;> try exact True.intro
  case encrypted a dest =>
    cases dest <;> try exact True.intro
    case pk i =>
      cases k <;> try exact True.intro
      case key j =>
        change Safe p phase (if i = j then a else .other)
        split
        · rename_i eq; subst j
          exact packet.resolve_left (by cases phase <;> simp [opaqueKey,closedToTTP,key.1])
        · trivial

theorem firstSafe {p phase m} (h : Safe p phase m) : Safe p phase (see "fst" [m]) := by
  cases m <;> first | exact h.1 | exact True.intro
theorem lastSafe {p phase m} (h : Safe p phase m) : Safe p phase (see "snd" [m]) := by
  cases m <;> first | exact h.2 | exact True.intro
theorem verifiedSafe {p phase m k} (h : Safe p phase m) : Safe p phase (see "verify_u" [m,k]) := by
  cases m <;> first | exact h.1 | exact True.intro

def publicName (x : M) : PV := match x with | .pub a => a | _ => ByteArray.empty
abbrev parties (σ : GS) : Parties :=
  ⟨publicName (raw σ "A" .pub),publicName (raw σ "B" .pub),publicName (raw σ "TEXT" .pub),publicName (raw σ "TTP" .pub)⟩
theorem pubForm {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    raw σ v .pub = .pub (publicName (raw σ v .pub)) := by
  obtain ⟨p,h⟩ := s ⟨v,.pub⟩
  unfold raw; rw [h]; rfl
theorem pubView {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    obs (raw σ v .pub) = .name (publicName (raw σ v .pub)) :=
  congrArg obs (pubForm s v)
theorem freshView {σ : GS} (s : σ.RespectsSorts deep.sig) (v : String) :
    obs (raw σ v .fresh) = .other := by
  obtain ⟨p,h⟩ := s ⟨v,.fresh⟩
  unfold raw; rw [h]; rfl

end GJMLocks.Fairness
