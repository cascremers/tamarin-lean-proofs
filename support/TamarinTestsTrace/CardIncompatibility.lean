import TamarinDyLean.ProtocolProofs.PairRoute
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundBindings

/-!
The terminal carries the cardholder verification method (CVM) from CVM
processing to the final commitment. NoCVM is available only at low value.
Online PIN requires an online authorization request (ARQC), excluding an
offline commit (TC). Track the two fields together through the terminal state.
-/

namespace CardIncompatibility
open DY Tamarin.Semantics Tamarin.Semantics.CausalPredecessor
open TamarinDyLean

/-- Only skip a rule when one of the tracked literals is provably different. -/
def incompatible : List String → List TheoryTerm → Bool
  | s :: ss, .pub t :: ts => s != t || incompatible ss ts
  | _ :: ss, _ :: ts => incompatible ss ts
  | _, _ => false

variable [Bytes.Def] [Bytes.Has Tamarin.AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory}

abbrev lit (s : String) : Msg FV PV := .pub s.toUTF8

theorem excluded (ok : SigOK T.sig) (hn : T.sig.nat = false) (θ : GSubst FV PV)
    (ss : List String) (ts : List TheoryTerm) (h : incompatible ss ts = true) :
    ss.map (fun x => (lit x).cls T.sig.equations) ≠
      ts.map (fun x => (x.inst θ).cls T.sig.equations) := by
  intro eq
  induction ss generalizing ts with
  | nil => cases ts <;> contradiction
  | cons s ss ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨head, tail⟩ := List.cons.inj eq
      cases t <;> simp only [incompatible] at h
      case pub v =>
        rcases Bool.or_eq_true_iff.mp h with diff | rest
        · have e : lit s = lit v := freeMessage_injective ok hn rfl rfl head
          exact (bne_iff_ne.mp diff) (String.toByteArray_inj.mp (Term.pub.inj e))
        · exact ih ts rest tail
      all_goals exact ih ts h tail

inductive Query where
  | high
  | offlinePIN

def Query.labels : Query → List String
  | .high => ["NoCVM", "High", "Terminal"]
  | .offlinePIN => ["OnlinePIN", "TC", "Terminal"]

def Query.fields : Query → List KeyExpr
  | .high => [.arg 6, .arg 10, .pub "Terminal"]
  | .offlinePIN => [.arg 6, .arg 7, .pub "Terminal"]

/-- The middle tag of the commitment distinguishes the terminal from the
issuer. The explicit OfflineAuth event is already specific to the terminal. -/
def Query.target : Query → TermProjection
  | .high => ⟨"Commit", false,
      [.pub "NoCVM", .pub "High", .app "fst" [.app "snd" [.arg 2]]]⟩
  | .offlinePIN => ⟨"OfflineAuth", false, [.pub "OnlinePIN", .pub "TC", .pub "Terminal"]⟩

def Query.route (q : Query) : ProjectedRoute TermProjection :=
  ⟨[], [⟨"Terminal_Processed_CVM_C8", false, q.fields⟩,
    ⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, q.fields⟩,
    ⟨"Terminal_Requested_Online_Authz_C8", false, q.fields⟩], [q.target]⟩

def Query.check (q : Query) (T : Theory) : Bool :=
  (T.protocolAndDeductionRules ++ [freshRule]).all
    (ProjectedRoute.checkExcept PairRoute.raw q.route (incompatible q.labels))

variable (ok : SigOK T.sig) (hn : T.sig.nat = false)
  (fstEq : Signature.pairing.rules[0] ∈ T.sig.equations)
  (sndEq : Signature.pairing.rules[1] ∈ T.sig.equations)
  {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
  {time : Rat}

include ok hn fstEq sndEq valid in
theorem impossible (q : Query) (checked : q.check T = true)
    {f : GFact FV PV T.sig.equations} (event : tr.actionOccursAt f time)
    (key : TermProjection.ground _ q.target f =
      some (q.labels.map (fun x => (lit x).cls T.sig.equations))) : False := by
  obtain ⟨_, _, _, ⟨v, mem, _⟩, _⟩ :=
    ProjectedRoute.soundExcept PairRoute.raw (TermProjection.ground _)
      (fun p f θ => PairRoute.natural fstEq sndEq θ p f)
      q.route (incompatible q.labels) checked _
      (fun ts θ => excluded ok hn θ q.labels ts) valid event ⟨q.target, .head _, key⟩
  exact List.not_mem_nil mem

include ok hn fstEq sndEq valid in
theorem noHigh (checked : Query.high.check T = true) {pan transaction : Msg FV PV}
    (event : tr.actionOccursAt ⟨"Commit", false,
      [(lit "Terminal").cls _, pan.cls _,
       (Msg.cls _ (.app "pair" [lit "Card", .app "pair" [lit "Terminal", transaction]]))]⟩ time) :
    False := by
  apply impossible ok hn fstEq sndEq valid .high checked event
  let c := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
  let yz : Msg FV PV := .app "pair" [lit "Terminal", transaction]
  have right : MsgE.applySym "snd" [c (.app "pair" [lit "Card", yz])] = c yz :=
    (Msg.cls_app "snd" [.app "pair" [lit "Card", yz]]).symm.trans
      (Msg.cls_eq_iff.mpr (EqE.inst sndEq (fun i => if i = 0 then lit "Card" else yz)))
  have left : MsgE.applySym "fst" [c yz] = c (lit "Terminal") :=
    (Msg.cls_app "fst" [yz]).symm.trans
      (Msg.cls_eq_iff.mpr (EqE.inst fstEq (fun i => if i = 0 then lit "Terminal" else transaction)))
  change some [c (lit "NoCVM"), c (lit "High"),
    MsgE.applySym "fst" [MsgE.applySym "snd" [c (.app "pair" [lit "Card", yz])]]] =
    some [c (lit "NoCVM"), c (lit "High"), c (lit "Terminal")]
  rw [right, left]

include ok hn fstEq sndEq valid in
theorem noOfflinePIN (checked : Query.offlinePIN.check T = true)
    (event : tr.actionOccursAt ⟨"OfflineAuth", false, []⟩ time) : False :=
  impossible ok hn fstEq sndEq valid .offlinePIN checked event rfl

end CardIncompatibility
