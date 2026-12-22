/-
  Helpers for the proofs of the ECC DAA theories (`examples/eurosp19-eccDAA`, design document §14
  item 37): their user equations (`verifyMAC`, `calcU`, `verifyCre`, `verifyBlindCre`, `calcR1`,
  `calcR2`, `checkAnon`) are subterm-convergent, but none has one of the shapes of the label library
  (`KnownEqs`, `RRule.userRoles`): their right-hand sides are constants or subterms deep inside the
  left-hand side. The proofs here do not need labels, only that a symbol which no equation has at its
  root builds a plain node (`app_noroot`, as `app_free` without `KnownEqs`), so that tuples and
  `multp(…)` terms are equal iff their arguments are.
-/
import TamarinDyLean.ProofFixture

set_option autoImplicit false

open DY

namespace Tamarin.DaaKit

open Tamarin

set_option linter.unusedSectionVars false

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **A symbol that no equation has at its root builds a node**, for any signature (`app_free`
    without `KnownEqs`): the smart constructor only rewrites at the root. -/
theorem app_noroot {sig : Semantics.Signature} {f : String} {args : List Bytes}
    (hms : (sig.multiset && f == "union" || sig.dh && Semantics.Signature.dhSyms.contains f ||
      sig.xor && f == "xor" || sig.dh && sig.bp && Semantics.Signature.bpSyms.contains f) = false)
    (hf : f ∉ sig.rules.filterMap Semantics.RRule.root?) (hac : sig.ac = [] := by rfl) :
    Tamarin.app sig f args = node f args := by
  obtain ⟨⟨⟨hms, hdh⟩, hxor⟩, hbp⟩ := Bool.or_eq_false_iff.1 hms |>.imp_left
    (fun h => Bool.or_eq_false_iff.1 h |>.imp_left Bool.or_eq_false_iff.1)
  have hx : ¬ (sig.xor && decide (f = "xor")) = true := by simpa [beq_iff_eq] using hxor
  have hu : ¬ (sig.multiset && decide (f = "union")) = true := by simpa [beq_iff_eq] using hms
  unfold Tamarin.app
  simp only [hu, hdh, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? f args with
    | none => rfl
    | some b => exact (hf (List.mem_filterMap.2 ⟨r, hr, Semantics.RRule.root?_of_rewrite hrw⟩)).elim
  rw [this]
  simp only [Semantics.Signature.acSym?, hac, List.find?_nil]

/-- Tuples of a signature whose `pair` builds a node. -/
theorem tuple_cons_of {sig : Semantics.Signature} (hp : ∀ a b : Bytes, Tamarin.app sig "pair" [a, b] = node "pair" [a, b])
    (x y : Bytes) (rest : List Bytes) : tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact hp _ _

/-- A public name is not a node. -/
theorem pub_ne_node (hbd : BytesDisjoint) (s : String) (f : String) (args : List Bytes) : pub s ≠ node f args := by
  intro h
  have h1 := hbd.app_lit s.toUTF8
  have h2 : (node f args).view? AppF = some { sym := f, args } := node_view f args
  rw [pub] at h
  rw [h, h2] at h1
  cases h1

/-- A fresh value is not a node. -/
theorem fresh_ne_node (hbd : BytesDisjoint) (t : Nat) (f : String) (args : List Bytes) :
    freshValue t 32 ≠ node f args := by
  intro h
  have h1 := hbd.app_rnd t 32
  rw [h, node_view] at h1
  cases h1

theorem pub_eq_node_iff (hbd : BytesDisjoint) {s f : String} {args : List Bytes} :
    pub s = node f args ↔ False := ⟨pub_ne_node hbd s f args, False.elim⟩

theorem node_eq_pub_iff (hbd : BytesDisjoint) {s f : String} {args : List Bytes} :
    node f args = pub s ↔ False := ⟨fun h => pub_ne_node hbd s f args h.symm, False.elim⟩

theorem fresh_eq_node_iff (hbd : BytesDisjoint) {t : Nat} {f : String} {args : List Bytes} :
    freshValue t 32 = node f args ↔ False := ⟨fresh_ne_node hbd t f args, False.elim⟩

theorem node_eq_fresh_iff (hbd : BytesDisjoint) {t : Nat} {f : String} {args : List Bytes} :
    node f args = freshValue t 32 ↔ False := ⟨fun h => fresh_ne_node hbd t f args h.symm, False.elim⟩

end Tamarin.DaaKit
