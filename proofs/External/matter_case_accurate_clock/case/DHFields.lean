import External.matter_case_accurate_clock.case.EphemeralDH
import TamarinDyLean.ProtocolProofs.ColumnInvariant

namespace MatterCASE.DHFields
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH DHObservation

open scoped Classical

abbrev cols : Exposure.Columns := [("Fabric",[2]),("In",[0]),("K",[0]),("NOsK",[2,3]),("Out",[0]),("RootSk",[0])]
abbrev input := ColumnInvariant.inputs cols
abbrev output := ColumnInvariant.outputs cols
abbrev values (ex : Exe) := ColumnInvariant.Values (fun x => Public (view ex x))
abbrev safe (ex : Exe) := ColumnInvariant.Holds cols (fun x => Public (view ex x))

theorem publicShare {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (share (fresh σ n)))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.fresh⟩
  change fresh σ n = .fresh k at value
  rw [value]
  exact sharePublic _

theorem publicVar {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) :
    Public (view ex (cls (σ ⟨n,.pub⟩))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.pub⟩
  rw [value]
  exact namePublic

private theorem reveal {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (n : String) {publicKey : Q} {t}
    (linked : cls (share (fresh σ n)) = publicKey) (leak : ex.trace.actionOccursAt (row "Leak_Eph" [publicKey]) t) :
    Public (view ex (cls (fresh σ n))) := by
  obtain ⟨k,value⟩ := fire.sorted ⟨n,.fresh⟩
  change fresh σ n = .fresh k at value
  rw [value] at linked ⊢
  have off : selected ex k = false := decide_eq_false (fun h => h.2 ⟨t,linked ▸ leak⟩)
  change Public (atom (selected ex k))
  rw [off]
  exact atomPublic

private theorem shareCongr {x y : M} (h : cls x = cls y) : cls (share x) = cls (share y) :=
  Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp h))

theorem revealedI {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[5] σ) : Public (view ex (cls (fresh σ "iEphsK"))) := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid R[5].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  apply reveal fire _ (publicKey := cls (v σ "iEphpK"))
  · exact (shareCongr (Option.some.inj (col eq 2))).symm.trans (Option.some.inj (col eq 1))
  · exact (fire.firingAt valid).action R[5].actions[1] (List.getElem_mem ..)

theorem revealedR {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[6] σ) : Public (view ex (cls (fresh σ "rEphsK"))) := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid R[6].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  apply reveal fire _ (publicKey := cls (v σ "rEphpK"))
  · exact (shareCongr (Option.some.inj (col eq 2))).symm.trans (Option.some.inj (col eq 1))
  · exact (fire.firingAt valid).action R[6].actions[1] (List.getElem_mem ..)

end MatterCASE.DHFields
