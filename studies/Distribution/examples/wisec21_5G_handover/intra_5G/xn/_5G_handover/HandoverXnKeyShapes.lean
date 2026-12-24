import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyIngredients
import TamarinDyLean.Replay.Semantics
import TamarinDyLean.ProtocolProofs.ConstructorLayers

#tamarin_dylean «5G_xn_handover».deep as «5G_xn_handover».KeyModel
namespace «5G_xn_handover».KeyModel
#tamarin_model_correspondence
end «5G_xn_handover».KeyModel

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem signatureOK : TamarinDyLean.SigOK T.sig := TamarinDyLean.SigOK.of_fragment
  KeyModel.bytes_disjoint KeyModel.confluent (TamarinDyLean.parts_of_report KeyModel.fragment).1

theorem tagParts {s t : String} {x y : M} (h : cls (tag s x) = cls (tag t y)) :
    s.toUTF8 = t.toUTF8 ∧ cls x = cls y := by
  have p := pairParts h
  exact ⟨Term.pub.inj (TamarinDyLean.freeMessage_injective signatureOK (by decide) rfl rfl p.1),p.2⟩

abbrev msg (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
structure Epoch (ex : Exe) where
  kind : Issuer
  allocatedSeed : kind ≠ .user
  subst : GSubst FV PV
  time : Nat
  fired : Execution.Fired T ex time kind.rule subst

abbrev Epoch.kamf {ex : Exe} (e : Epoch ex) := kd (e.subst seed) (e.subst supi)

/-- The four UE states keep the same subscriber and AMF key. Each selected
pair begins either in the initial setup or at a handover reset. -/
def ueViews : List TermProjection :=
  ["St_1_UE","St_2_UE","St_3_UE","St_4_UE"].map fun s => ⟨s,false,[.arg 0,.arg 4]⟩
abbrev ueStarts := [(R[7],R[7].conclusions[6]),(R[34],R[34].conclusions[6])]
theorem ueChecked : rules.all (StateProvenance.check ueViews ueStarts) = true := by decide +kernel

theorem amfEpoch {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[33] σ) :
    ∃ e : Epoch ex, cls (e.subst supi) = cls (σ supi) ∧ cls e.kamf = cls (msg σ "K_AMF") := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := StateProvenance.originIn ueViews ueStarts ueChecked valid finish
    R[33].premises[0] (List.getElem_mem ..) (k := [cls (σ supi),cls (msg σ "K_AMF")]) rfl
  change ep ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eqs := Option.some.inj (show some [cls (τ supi),cls (kd (τ seed) (τ supi))] =
      some [cls (σ supi),cls (msg σ "K_AMF")] from eq)
    exact ⟨⟨.initial,by decide,τ,j,made⟩,(List.cons.inj eqs).1,(List.cons.inj (List.cons.inj eqs).2).1⟩
  · have eqs := Option.some.inj (show some [cls (τ supi),cls (kd (τ seed) (τ supi))] =
      some [cls (σ supi),cls (msg σ "K_AMF")] from eq)
    exact ⟨⟨.reset,by decide,τ,j,made⟩,(List.cons.inj eqs).1,(List.cons.inj (List.cons.inj eqs).2).1⟩

theorem userOrigin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[33] σ) :
    ∃ τ j, Execution.Fired T ex j R[6] τ ∧ cls (τ supi) = cls (σ supi) := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := finish.origin valid R[33].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨τ,j,made,Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)⟩

/-- KDF outputs can be distinguished from fresh seed values in each of these
state fields, even after the corresponding keys have been disclosed. -/
private def derivedCols : Columns :=
  [("St_1_SRAN",[1,3]),("St_1_UE",[5]),("St_1_CN",[2]),("St_2_CN",[2])]
private theorem derivedCheck : rules.all (ProjectionFlow.check operation derivedCols (fun _ _ => false)) = true := by decide +kernel
private abbrev atoms (n : Nat) (m : FV) : Bits := fun _ => decide (m = n)
private theorem laws (n : Nat) : (ProjectionFlow.algebra operation (atoms n)).Respects E := Exposure.respects (by decide +kernel) n

theorem storedDerived {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (step : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (x : M)
    (field : cls x ∈ select derivedCols (p.inst E σ)) (n : Nat) : cls x ≠ cls (.fresh n) := by
  have safe := step.premise_invariant valid (ProjectionFlow.Safe (laws n) derivedCols) (by
    intro i r σ fired member pre p hp
    exact ProjectionFlow.preserves (T := T) (laws n) derivedCols fired.sorted _ (List.all_eq_true.mp derivedCheck r member)
      (by intros; contradiction) pre p hp) p mem
  intro eq
  have image := safe _ field
  rw [eq] at image
  have bit := congrFun image []
  change decide (n = n) = false at bit
  simp at bit

theorem kdNotFresh (a b : M) (n : Nat) : cls (kd a b) ≠ cls (.fresh n) := by
  intro eq
  have bit := congrFun (congrArg ((ProjectionFlow.algebra operation (atoms n)).onClass (laws n)) eq) []
  change false = decide (n = n) at bit
  simp at bit

end «5G_xn_handover».KeySecurity
