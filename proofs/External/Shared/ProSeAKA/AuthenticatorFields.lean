import External.Shared.ProSeAKA.DerivedSecrecy
import TamarinDyLean.ProtocolProofs.ScheduledOrigins

namespace CorpusLarge.Prose
open Tamarin.Semantics ConstructorOccurrence Derivation

/-- Constructor argument lists visible from the chosen source field. -/
def applications (name : String) (term : TheoryTerm) :=
  ((ConstructorOccurrence.encode (observe name) term).fields.filterMap fun
    | .application xs => some xs
    | .variable _ => none)

def argumentList (name : String) (term : TheoryTerm) (index : Nat := 0) : List TheoryTerm :=
  (applications name term)[index]?.getD []

abbrev binaryCong (m : Variant) (name : String) {a b c d : M} (h : m.cls a = m.cls c) (k : m.cls b = m.cls d) :
    m.cls (call name a b) = m.cls (call name c d) :=
  TamarinDyLean.cls_app_congr name [] [a,b] [c,d] (by simp only [List.map_cons,List.map_nil,List.cons.injEq]; exact ⟨h,k,trivial⟩)

theorem decryptSame (m : Variant) {x y k l : M} (cipher : m.cls (call "senc" x k) = m.cls (call "senc" y l))
    (key : m.cls k = m.cls l) : m.cls x = m.cls y := by
  have dec (a b : M) : m.cls (call "sdec" (call "senc" a b) b) = m.cls a := by
    have ax : Signature.symmetricEncryption.rules[0] ∈ m.equations := by cases m <;> decide +kernel
    exact Msg.cls_eq_iff.mpr (.inst ax (fun | 0 => a | _ => b))
  exact (dec x k).symm.trans ((binaryCong m "sdec" cipher key).trans (dec y l))

end CorpusLarge.Prose
