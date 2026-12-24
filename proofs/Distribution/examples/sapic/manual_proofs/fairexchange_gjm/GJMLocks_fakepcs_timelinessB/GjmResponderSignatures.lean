import Generated.Correspondence.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.EquationModel

namespace GJMLocks.ResponderSignature
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev R := deep.protocolAndDeductionRules
abbrev GS := GSubst FV PV
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex

/-- Only plaintext, private-key identities and signatures need to be distinguished.
Allow inspection of encrypted payloads and private contract signatures in the invariant. -/
inductive View where
  | name (a : PV)
  | other
  | pair (a b : View)
  | key (a : View)
  | signed (m k : View)

def see (fn : FunctionSymbolName) (xs : List View) : View :=
  match fn.text, xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] | "snd", [.pair _ a] => a
  | "sk", [a] => .key a
  | "sign_u", [m,k] => .signed m k
  | "verify_u", [.signed m _,_] => m
  | "pcs", [m,_,_] | "convertpcs", [_,m] | "aenc_u", [m,_] | "adec_u", [m,_] => m
  | _, _ => .other

def model : EquationModel FV PV View := ⟨fun _ => .other,.name,see⟩
theorem sound : model.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
noncomputable abbrev view := model.onClass sound
noncomputable abbrev v (m : M) := view (Q m)

structure Target where
  a : PV
  b : PV
  text : PV
  ttp : PV

abbrev body (p : Target) : View :=
  .pair (.pair (.name p.a) (.pair (.name p.b) (.pair (.name p.text)
    (.pair (.name "TTP".toUTF8) (.name p.ttp))))) (.name "2".toUTF8)

/-- Data permitted before the named responder has signed this contract or been corrupted. -/
def Safe (p : Target) : View → Prop
  | .name _ | .other => True
  | .pair a b => Safe p a ∧ Safe p b
  | .key a => a ≠ .name p.b
  | .signed m k => Safe p m ∧ ¬ (m = body p ∧ k = .key (.name p.b))

def Matches (p : Target) (a b text ttp : View) : Prop :=
  a = .name p.a ∧ b = .name p.b ∧ text = .name p.text ∧ ttp = .name p.ttp

def clean (p : Target) : List View → Prop
  | [] => True
  | x :: xs => Safe p x ∧ clean p xs

-- These linear state facts follow a responder start or receipt of its signature.
def afterSignature : List String := ["State_111111111111",
  "State_1111111111111",
  "State_111111211111",
  "State_1111112111111",
  "State_111111211111111",
  "State_1111112111111111",
  "State_11111121111111111",
  "State_111111221111",
  "State_1111112211111",
  "State_111111221111111",
  "State_1111112211111111",
  "State_11111122111111111",
  "State_111112211",
  "State_1111122111",
  "State_11111221111",
  "State_111112221",
  "State_1111122211",
  "State_11111222111",
  "State_111112221111",
  "State_11111222111111",
  "State_11111222111121"]

-- These states descend from the rule which records corruption.
def afterCorrupt : List String := ["Semistate_211111",
  "State_2111",
  "State_21111",
  "State_211111",
  "State_2111111"]

def guard (p : Target) (n : String) (xs : List View) : Prop :=
  if n ∈ afterSignature then
    match xs with
    | a :: b :: text :: ttp :: _ => ¬ Matches p a b text ttp
    | _ => True
  else if n ∈ afterCorrupt then
    match xs with
    | x :: _ => x ≠ .name p.b
    | _ => True
  else True

noncomputable def state (p : Target) (fact : GFact FV PV E) : Prop :=
  clean p (fact.args.map view) ∧ guard p fact.name (fact.args.map view)

abbrev pubVar (σ : GS) (x : String) := σ ⟨x,.pub⟩
def nameOf (x : M) : PV :=
  match x with
  | .pub a => a
  | _ => ByteArray.empty

theorem pubForm {σ : GS} (s : σ.RespectsSorts deep.sig) (x : String) :
    pubVar σ x = .pub (nameOf (pubVar σ x)) := by
  obtain ⟨a,eq⟩ := s ⟨x,.pub⟩
  unfold pubVar
  rw [eq]
  rfl

theorem pubView {σ : GS} (s : σ.RespectsSorts deep.sig) (x : String) :
    v (pubVar σ x) = .name (nameOf (pubVar σ x)) :=
  congrArg v (pubForm s x)

theorem freshView {σ : GS} (s : σ.RespectsSorts deep.sig) (x : String) :
    v (σ ⟨x,.fresh⟩) = .other := by
  obtain ⟨a,eq⟩ := s ⟨x,.fresh⟩
  rw [eq]
  rfl

abbrev params (σ : GS) : Target :=
  ⟨nameOf (pubVar σ "A"),nameOf (pubVar σ "B"),nameOf (pubVar σ "TEXT"),nameOf (pubVar σ "TTP")⟩

abbrev startEvent := R[47].actions[1]
def substFor (p : Target) : GS := fun var =>
  .pub (match var.name with
  | "A" => p.a | "B" => p.b | "TEXT" => p.text | _ => p.ttp)

structure History extends Target where
  ex : Exe
  valid : ex.Valid deep.sig R
  noStart : ∀ t, ¬ ex.trace.actionOccursAt (startEvent.inst E (substFor toTarget)) t
  noCorrupt : ∀ t, ¬ ex.trace.actionOccursAt ⟨"Corrupt",false,[Q (.pub b)]⟩ t

/-- The three event arguments are determined by the signatories, the contract text,
and the identity of the trusted third party. -/
def startArgs (a b text ttp : M) : List M :=
  let authority := Term.app "pair" [.pub "TTP".toUTF8,ttp]
  let contract := Term.app "pair" [a,.app "pair" [b,.app "pair" [text,authority]]]
  let sig := Term.app "sign_u" [.app "pair" [contract,.pub "2".toUTF8],.app "sk" [b]]
  [a,b,.app "pcs" [sig,.app "pk" [a],.app "pk" [authority]]]

theorem startEq {p : Target} {σ : GS} (s : σ.RespectsSorts deep.sig)
    (hit : Matches p (v (pubVar σ "A")) (v (pubVar σ "B"))
      (v (pubVar σ "TEXT")) (v (pubVar σ "TTP"))) :
    startEvent.inst E σ = startEvent.inst E (substFor p) := by
  simp only [Matches,pubView s,View.name.injEq] at hit
  obtain ⟨a,b,t,u⟩ := hit
  have eqA := (pubForm s "A").trans (congrArg Term.pub a)
  have eqB := (pubForm s "B").trans (congrArg Term.pub b)
  have eqText := (pubForm s "TEXT").trans (congrArg Term.pub t)
  have eqTtp := (pubForm s "TTP").trans (congrArg Term.pub u)
  change (⟨"Bstarted",false,(startArgs (pubVar σ "A") (pubVar σ "B")
    (pubVar σ "TEXT") (pubVar σ "TTP")).map Q⟩ : GFact FV PV E) = _
  rw [eqA,eqB,eqText,eqTtp]
  rfl

theorem noStartHere (h : History) {i r σ} (fire : Fire h.ex i r σ) (occ : startEvent ∈ r.actions) :
    ¬ Matches h.toTarget (v (pubVar σ "A")) (v (pubVar σ "B")) (v (pubVar σ "TEXT")) (v (pubVar σ "TTP")) := by
  intro hit
  apply h.noStart _
  rw [← startEq fire.sorted hit]
  exact (fire.firingAt h.valid).action startEvent occ

abbrev corruptEvent := R[117].actions[1]

theorem noCorruptHere (h : History) {i r σ} (fire : Fire h.ex i r σ)
    (occ : corruptEvent ∈ r.actions) : v (pubVar σ "x") ≠ .name h.b := by
  intro hit
  rw [pubView fire.sorted] at hit
  have act := (fire.firingAt h.valid).action corruptEvent occ
  apply h.noCorrupt _
  have eq : pubVar σ "x" = .pub h.b :=
    (pubForm fire.sorted _).trans (congrArg Term.pub (View.name.inj hit))
  change h.ex.trace.actionOccursAt ⟨"Corrupt",false,[Q (pubVar σ "x")]⟩ _ at act
  rwa [eq] at act


theorem fstSafe {p : Target} {x : View} (hx : Safe p x) : Safe p (see "fst" [x]) := by
  cases x <;> first | exact hx.1 | exact True.intro

theorem sndSafe {p : Target} {x : View} (hx : Safe p x) : Safe p (see "snd" [x]) := by
  cases x <;> first | exact hx.2 | exact True.intro

theorem verifySafe {p : Target} {x y : View} (hx : Safe p x) : Safe p (see "verify_u" [x,y]) := by
  cases x <;> first | exact hx.1 | exact True.intro

theorem signSafe {p : Target} {m k : View} (data : Safe p m) (key : Safe p k) :
    Safe p (.signed m k) := by
  refine ⟨data,fun ⟨_,eq⟩ => ?_⟩
  rw [eq] at key
  exact key rfl

abbrev Preserves (r : Tamarin.Semantics.Rule) := ∀ (h : History) {i σ}, Fire h.ex i r σ →
  (∀ p ∈ r.premises, state h.toTarget (p.inst E σ)) →
  ∀ c ∈ r.conclusions ++ r.actions, state h.toTarget (c.inst E σ)

end GJMLocks.ResponderSignature
