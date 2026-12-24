import External.lb_rcppa.lbrcppa02.Theory
import TamarinDyLean.ProtocolProofs.SymmetricAlgebra
import TamarinDyLean.ProtocolProofs.UnreachableRule
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace LB_RCPPA.Reachability
open Tamarin.Semantics GroundExecution
abbrev sourceTheory := LB_RCPPA.deep
abbrev E := sourceTheory.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

private theorem respects : symmetricAlgebra.Respects E := by
  apply symmetricAlgebra_respects
  intro e he
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

variable {tr : Trace FV PV E}

/-- Setup publishes a unary public key. The ring-message rule requires a pair
in the same field of the registered public parameters. -/
theorem noGenerate {t σ} (fire : FiringAt sourceTheory tr t sourceTheory.rules[14] σ) : False := by
  obtain ⟨ep, he, τ, _, _, _, same⟩ :=
    fire.origin sourceTheory.rules[14].premises[8] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[0], sourceTheory.rules[0].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have fields := congrArg (fun f : GFact FV PV E => f.args[1]?) same
  have mismatch : cls (.app "pk" [τ ⟨"msk_sig",.fresh⟩]) =
      cls (.app "pair" [σ ⟨"N",.msg⟩, σ ⟨"mpk_sig",.msg⟩]) := Option.some.inj fields
  have images := congrArg (symmetricAlgebra.onClass respects) mismatch
  change Term.app "pk" _ = Term.app "pair" _ at images
  exact (by decide : ("pk" : Tamarin.Semantics.FunctionSymbolName) ≠ "pair") (Term.app.inj images).1

theorem noVerify {t σ} (fire : FiringAt sourceTheory tr t sourceTheory.rules[16] σ) : False :=
  fire.requires_rule sourceTheory.rules[16].premises[0] (List.getElem_mem ..)
    (by intro ep he; change ep ∈ [(sourceTheory.rules[14],sourceTheory.rules[14].conclusions[0])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noGenerate

/-- Instantiating both times in the update uniqueness restriction with the
same firing would require a time to precede itself. -/
theorem noUpdateInit (adm : sourceTheory.IsAdmissibleTrace tr) {t σ}
    (fire : FiringAt sourceTheory tr t sourceTheory.rules[26] σ) : False := by
  have seen := fire.action sourceTheory.rules[26].actions[0] (List.getElem_mem ..)
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have law := adm.2 LB_RCPPA.unique_update.deep
    (List.getElem_mem (l := sourceTheory.restrictions) (n := 25) (by decide))
  have p := sourceTheory.built_term (by intro h; contradiction) fire.sorted
    (.var ⟨"ppid",.msg⟩) (by decide +kernel)
  have a := sourceTheory.built_term (by intro h; contradiction) fire.sorted
    (.var ⟨"RTA",.pub⟩) (by decide +kernel)
  exact Rat.lt_irrefl (law θ b.sorted _ p _ a _ a t t ⟨seen,seen⟩)

theorem noUpdateKey (adm : sourceTheory.IsAdmissibleTrace tr) {t σ}
    (fire : FiringAt sourceTheory tr t sourceTheory.rules[28] σ) : False :=
  fire.requires_rule sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
    (by intro ep he; change ep ∈ [(sourceTheory.rules[26],sourceTheory.rules[26].conclusions[0])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) (noUpdateInit adm)

theorem noUpdateComplete (adm : sourceTheory.IsAdmissibleTrace tr) {t σ}
    (fire : FiringAt sourceTheory tr t sourceTheory.rules[30] σ) : False :=
  fire.requires_rule sourceTheory.rules[30].premises[0] (List.getElem_mem ..)
    (by intro ep he; change ep ∈ [(sourceTheory.rules[28],sourceTheory.rules[28].conclusions[0])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) (noUpdateKey adm)

end LB_RCPPA.Reachability

