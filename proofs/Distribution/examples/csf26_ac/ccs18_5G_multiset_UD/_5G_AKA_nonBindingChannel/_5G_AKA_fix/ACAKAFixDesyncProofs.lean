import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Theory
import Distribution.examples.ccs18_5G.Shared.AkaTrace
import Distribution.examples.ccs18_5G.Shared.AkaMultisetLength
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.ACMultiset

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix»

-- Use the named trace on the DyLean side of the correspondence.
local instance : DY.ExecTrace.Def := ⟨TracePart.Exec⟩

namespace Desync

-- Recheck the 24 steps in the target theory. Its sequence numbers use user-defined add.
#aka_ac_trace AFDesync add

/-- The one `Greater_Or_Equal_Than` of the trace: its arguments. -/
def X0 : Bytes := (.app "add" [.pub "1", .app "add" [.pub "1", .app "add" [.pub "1", .fresh 16]]] : GTerm).eval sig
def Y0 : Bytes := (.app "add" [.pub "1", .app "add" [.pub "1", .fresh 16]] : GTerm).eval sig

/-- The restrictions on the replayed trace. -/
theorem restrictions_hold : Restrictions s24 := by
  refine ⟨?_, ?_, trivial⟩
  · intro HN1 HN2 supi i j ⟨hi, hj⟩
    rw [actionAt_iff] at hi hj
    have hall : (actionsOf (A := Action) s24).all (fun p => (actionsOf (A := Action) s24).all (fun q =>
        match p.2, q.2 with
        | .user (.Subscribe s h), .user (.Subscribe s' h') =>
          !(decide (s = s')) || (decide (p.1 = q.1) && decide (h = h'))
        | _, _ => true)) = true := by native_decide
    have := List.all_eq_true.1 (List.all_eq_true.1 hall _ hi) _ hj
    simpa using this
  · intro x _ y i hi ⟨z, _, hz⟩
    rw [actionAt_iff] at hi
    have hall : (actionsOf (A := Action) s24).all (fun p => match p.2 with
        | .user (.Greater_Or_Equal_Than x y) => decide (x = X0 ∧ y = Y0)
        | _ => true) = true := by native_decide
    have := List.all_eq_true.1 hall _ hi
    simp only [decide_eq_true_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    have app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
      app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args
    rw [app_add] at hz
    exact mkUnionN_ne_of_length (u := "add") (x := X0) (y := Y0) (z := z)
      (by native_decide) (by native_decide) hz

end Desync

open Desync

theorem executability_desync_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep executability_desync.deep :=
  executability_desync.semantics_iff.2
    ⟨s24, reachable, linear, restrictions_hold,
      (executability_desync.deep_iff s24).2 (TamarinDyLean.ev_true (actAt_iff s24) (by native_decide))⟩

theorem executability_desync_proof : executability_desync :=
  executability_desync.semantics_iff.1 executability_desync_semantics

end «5G_aka_fix»
