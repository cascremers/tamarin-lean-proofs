import External.looping_signal.Signal.SecrecyTags
import External.looping_signal_revealing.SignalRevealing.Theory

namespace SignalSecrecy
open Tamarin.Semantics DHObservation SealedExposure
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Both variants use the same signature. The revealing variant has separate
long-term key disclosures and an additional ephemeral-key disclosure. -/
def theoryFor (split : Bool) : Theory :=
  let t := if split then SignalRevealing.deep else Signal.deep
  ⟨Signal.deep.sig,t.rules,t.restrictions,t.lemmas⟩

abbrev keyNames : Bool → List String
  | false => ["LtkReveal"]
  | true => ["RevealLtk","RevealPre"]

structure History (split : Bool) where
  ex : Execution FV PV E
  valid : ex.Valid Signal.deep.sig (theoryFor split).protocolAndDeductionRules
  a : C
  b : C
  longTerm : ∀ who, Own a b who → ∀ name ∈ keyNames split, ∀ t, ¬ ex.trace.actionOccursAt (row name [who]) t
  ephemeral : split = true → ∀ t, ¬ ex.trace.actionOccursAt (row "RevealEphemeral" [a,b]) t

noncomputable abbrev History.tags {s} (h : History s) := tagsFor h.ex h.a h.b
abbrev History.inv {s} (h : History s) := invariant h.tags h.a h.b
abbrev History.fire {s} (h : History s) := Execution.Fired (theoryFor s) h.ex

def Every {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Every p xs

theorem every_iff {α : Type} {p : α → Prop} (xs : List α) : Every p xs ↔ ∀ x ∈ xs, p x := by
  induction xs with
  | nil => simp [Every]
  | cons x xs ih => simp only [Every,ih,List.mem_cons,forall_eq_or_imp]

def Preserves {s} (h : History s) (r : Rule) : Prop :=
  ∀ i σ, h.fire i r σ → Every h.inv (r.inst E σ).premises →
    Every h.inv ((r.inst E σ).conclusions ++ (r.inst E σ).actions)

theorem History.stamp {s} (h : History s) {i r σ} (fire : h.fire i r σ) (name : String)
    (fr : row "Fr" [cls (F σ name)] ∈ (r.inst E σ).premises) :
    Stamped h.tags (F σ name) (∃ o ∈ owners (r.inst E σ), Own h.a h.b o)
      ([cls (F σ name),h.a,h.b] ∈ sends (r.inst E σ)) :=
  allocationTags fire h.valid (by cases s <;> decide +kernel) h.a h.b name fr

abbrev keygen := Signal.deep.rules[0]
abbrev sender (s : Bool) := if s then SignalRevealing.deep.rules[4] else Signal.deep.rules[2]
abbrev sendRule := Signal.deep.rules[3]
abbrev receiver (s : Bool) := if s then SignalRevealing.deep.rules[6] else Signal.deep.rules[4]
abbrev receiveRule (s : Bool) := if s then SignalRevealing.deep.rules[7] else Signal.deep.rules[5]
abbrev outerSend (s : Bool) := if s then SignalRevealing.deep.rules[8] else Signal.deep.rules[6]
abbrev outerReceive (s : Bool) := if s then SignalRevealing.deep.rules[9] else Signal.deep.rules[7]

theorem keygenPreserves {s} (h : History s) : Preserves h keygen := by
  intro i σ fire _
  have tagged (name : String) (fr : row "Fr" [cls (F σ name)] ∈ (keygen.inst E σ).premises) :
      Stamped h.tags (F σ name) (Own h.a h.b (cls (P σ "A"))) False := by
    have stamp := h.stamp fire name fr
    change Stamped _ _ (∃ o ∈ [cls (P σ "A")], Own h.a h.b o) (_ ∈ ([] : List (List C))) at stamp
    simpa only [List.mem_singleton,exists_eq_left,List.not_mem_nil] using stamp
  have l := tagged "ltk" (List.mem_cons_self ..)
  have p := tagged "prek" (.tail _ (.head _))
  refine ⟨⟨fun own => ⟨l.scalar own,p.scalar own⟩,fun other =>
    ⟨⟨l.public other,l.clear id⟩,⟨p.public other,p.clear id⟩⟩⟩,?_,l.share,p.share,trivial⟩
  exact fun own => ⟨shareMarked _ (l.scalar own),shareMarked _ (p.scalar own)⟩

theorem freshKnowledge {s} (h : History s) : Preserves h freshKRule := by
  intro i σ fire _
  have tag := h.stamp fire "x" (.head _)
  change Stamped _ _ (∃ o ∈ ([] : List C), Own h.a h.b o) (_ ∈ ([] : List (List C))) at tag
  have label : Stamped h.tags (F σ "x") False False := by simpa using tag
  exact ⟨⟨label.public id,label.clear id⟩,trivial⟩

theorem publicKnowledge {s} (h : History s) : Preserves h pubKRule := by
  intro i σ fire _
  obtain ⟨n,eq⟩ := fire.sorted ⟨"x",.pub⟩
  change P σ "x" = .pub n at eq
  change Safe (view h.tags (cls (P σ "x"))) ∧ True
  rw [eq]
  exact ⟨⟨namePublic,rfl⟩,trivial⟩

theorem keyDisclosure {s} (h : History s) {r : Rule} {i σ} (fire : h.fire i r σ)
    (who : C) (name : String) (allowed : name ∈ keyNames s)
    (p : Fact TheoryTerm) (mem : p ∈ r.actions) (val : p.inst E σ = row name [who]) :
    ¬ Own h.a h.b who := by
  intro own
  exact h.longTerm who own name allowed _ (val ▸ (fire.firingAt h.valid).action p mem)

theorem ordinaryReveal (h : History false) : Preserves h Signal.deep.rules[1] := by
  intro i σ fire pre
  have quiet := keyDisclosure h fire (cls (P σ "A")) "LtkReveal" (.head _)
    Signal.deep.rules[1].actions[0] (.head _) rfl
  exact ⟨(pre.1.2 quiet).1,(pre.1.2 quiet).2,trivial,trivial⟩

theorem separateLtk (h : History true) : Preserves h SignalRevealing.deep.rules[1] := by
  intro i σ fire pre
  have quiet := keyDisclosure h fire (cls (P σ "A")) "RevealLtk" (.head _)
    SignalRevealing.deep.rules[1].actions[0] (.head _) rfl
  exact ⟨(pre.1.2 quiet).1,trivial,trivial⟩

theorem separatePrekey (h : History true) : Preserves h SignalRevealing.deep.rules[2] := by
  intro i σ fire pre
  have quiet := keyDisclosure h fire (cls (P σ "A")) "RevealPre" (.tail _ (.head _))
    SignalRevealing.deep.rules[2].actions[0] (.head _) rfl
  exact ⟨(pre.1.2 quiet).2,trivial,trivial⟩

theorem separateEphemeral (h : History true) : Preserves h SignalRevealing.deep.rules[3] := by
  intro i σ fire pre
  have quiet : cls (P σ "A") ≠ h.a ∨ cls (P σ "B") ≠ h.b := by
    classical
    by_cases left : cls (P σ "A") = h.a
    · right
      intro right
      have ev := (fire.firingAt h.valid).action SignalRevealing.deep.rules[3].actions[0] (.head _)
      change h.ex.trace.actionOccursAt (row "RevealEphemeral" [cls (P σ "A"),cls (P σ "B")]) _ at ev
      rw [left,right] at ev
      exact h.ephemeral rfl _ ev
    · exact .inl left
  exact ⟨pre.1 quiet,trivial,trivial⟩

end SignalSecrecy
