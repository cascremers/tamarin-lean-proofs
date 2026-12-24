import TamarinDyLean.ProtocolProofs.PairRoute
import TamarinDyLean.ProtocolProofs.EquationModel

namespace DaaEndorsement
open Tamarin.Semantics CausalPredecessor

/-! Follow an endorsement key through the host's state and the secure
channel. An unrelated channel message cannot supply a returnEK response. -/

inductive Shape where
  | tag (s : PV)
  | pair (a b : Shape)
  | other

/-- Only the outer pair structure and the names of public constants matter.
Both encryption and decryption are interpreted by their first argument. -/
def shape : EquationModel FV PV Shape where
  pub := .tag
  fresh := fun _ => .other
  app f xs := match f.text, xs with
    | "pair", [a,b] => .pair a b
    | "fst", [.pair a _] => a
    | "snd", [.pair _ b] => b
    | "senc", [a,_] | "sdec", [a,_] | "aenc", [a,_] | "adec", [a,_] => a
    | _, _ => .other

def notReturn : TheoryTerm → Bool
  | .pub t => t != "returnEK"
  | .app "pair" [_,_] | .app "snd" [.pub _] => true
  | _ => false

def skip : List TheoryTerm → Bool
  | [_, t] => notReturn t
  | _ => false

variable {T : Theory}

private theorem wrongTag {E : List Equation} (ok : shape.Respects E)
    (θ : GSubst FV PV) (t : TheoryTerm) (h : notReturn t = true) :
    Msg.cls E (.pub "returnEK".toUTF8 : Msg FV PV) ≠ (t.inst θ).cls E := by
  intro eq
  have mismatch := shape.sound ok (Msg.cls_eq_iff.mp eq)
  unfold notReturn at h
  split at h
  next v =>
    change Shape.tag "returnEK".toUTF8 = .tag v.toUTF8 at mismatch
    exact (bne_iff_ne.mp h) (String.toByteArray_inj.mp (Shape.tag.inj mismatch)).symm
  next a b =>
    change Shape.tag _ = Shape.pair (shape.eval (a.inst θ)) (shape.eval (b.inst θ)) at mismatch
    contradiction
  next => change Shape.tag _ = Shape.other at mismatch; contradiction
  next => contradiction

def key (i : Nat) : List KeyExpr := [.arg i, .pub "returnEK"]
def response : List KeyExpr := [.app "snd" [.app "fst" [.arg 2]], .app "snd" [.arg 2]]
def source : TermProjection := ⟨"TPM2_EK_Created", false, key 2⟩
def target : TermProjection := ⟨"Check_Ek", false, key 0⟩

def route : ProjectedRoute TermProjection :=
  ⟨[source], [⟨"EK_FOR_ISSUER", true, key 0⟩, ⟨"Host_State_01", false, key 2⟩,
    ⟨"In_S", false, response⟩, ⟨"Sec", false, response⟩, ⟨"Out_S", false, response⟩], [target]⟩

theorem origin (ok : shape.Respects T.sig.equations)
    (fstEq : Signature.pairing.rules[0] ∈ T.sig.equations)
    (sndEq : Signature.pairing.rules[1] ∈ T.sig.equations)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.checkExcept PairRoute.raw route skip) = true)
    (typed : (T.actionPatterns "TPM2_EK_Created").all (fun a =>
      !a.persistent && a.args.length == 3 && a.args.all (Term.declared T.sig)) = true)
    (hn : TamarinDyLean.NatSyms T.sig)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {pke : Msg FV PV} {i : Rat}
    (seen : tr.actionOccursAt ⟨"Check_Ek", false, [pke.cls _]⟩ i) :
    ∃ a : Msg FV PV, a.Built T.sig ∧ ∃ b : Msg FV PV, b.Built T.sig ∧
      ∃ j, tr.actionOccursAt ⟨"TPM2_EK_Created", false, [a.cls _, b.cls _, pke.cls _]⟩ j := by
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
  let k := [cls pke, cls (.pub "returnEK".toUTF8)]
  have outside : ∀ ts (θ : GSubst FV PV), skip ts = true →
      k ≠ ts.map (fun x => cls (x.inst θ)) := by
    rintro ts θ h eq
    unfold skip at h
    split at h
    next _ t => exact wrongTag ok θ t h (List.cons.inj (List.cons.inj eq).2).1
    next => contradiction
  obtain ⟨j, f, event, ⟨proj, mem, hit⟩, _⟩ :=
    ProjectedRoute.soundExcept PairRoute.raw (TermProjection.ground _)
      (fun p f θ => PairRoute.natural fstEq sndEq θ p f)
      route skip checked k outside valid seen ⟨target, .head _, rfl⟩
  obtain rfl := List.mem_singleton.mp mem
  have name : f.name = "TPM2_EK_Created" := by
    unfold TermProjection.ground TermProjection.key at hit
    split at hit
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs, built, rfl⟩ := T.action_arguments _ 3 hn typed valid event name
  change some [cls (xs 2), cls (.pub "returnEK".toUTF8)] = some k at hit
  change tr.actionOccursAt ⟨"TPM2_EK_Created", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ j at event
  have last : cls (xs 2) = cls pke := (List.cons.inj (Option.some.inj hit)).1
  rw [last] at event
  exact ⟨xs 0, built 0, xs 1, built 1, j, event⟩

end DaaEndorsement
