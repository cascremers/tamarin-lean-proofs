import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Runs
import TamarinDyLean.ProtocolProofs.ChannelOrigin

/-! The authentic channel between the devices and the user. A message received on it was sent
earlier by a rule with the same channel name. -/

namespace BLE_SC_JW_NC_PE_OOB.Channel
open Tamarin.Semantics Basics Runs TupleTags

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem tagSig : TagSignature FV PV E := ⟨by decide +kernel,by decide +kernel,litInj⟩

/-- The tag of a channel message names the kind of interaction. -/
def tag (label : String) : Tag := ⟨0,[.left],label⟩

theorem tagHolds {p : Fact TheoryTerm} {label : String} {rest : TheoryTerm}
    (h : p.args[0]? = some (.app "pair" [.pub label,rest])) (σ : GSubst FV PV) :
    (tag label).holds (p.inst E σ).args := by
  unfold Tag.holds
  change Option.map (field [.left]) (p.inst E σ).args[0]? = _
  rw [argOf h σ]
  simp only [Option.map_some,Option.some.injEq]
  exact fstPair _ _

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- A message received on the authentic channel was sent with the same arguments. -/
theorem transmit {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "In_A") (label : String) (seen : (tag label).holds (p.inst E σ).args) :
    ∃ ep ∈ (T.producers "Out_A").filter (fun ep => [tag label].all (fun t => t.fits ep.2)),
      ∃ τ j, j < i ∧ Fired ex j ep.1 τ ∧ (ep.2.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨d,hd,τ1,j1,l1,f1,e1⟩ := fire.origin valid p hp
  rw [hn] at hd
  change d ∈ [(R[1],R[1].conclusions[0])] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨d2,hd2,τ2,j2,l2,f2,e2⟩ := f1.origin valid R[1].premises[0] (List.getElem_mem ..)
  change d2 ∈ [(R[0],R[0].conclusions[0])] at hd2
  obtain rfl := List.mem_singleton.mp hd2
  obtain ⟨ep,hep,τ3,j3,l3,f3,e3⟩ := f2.origin valid R[0].premises[0] (List.getElem_mem ..)
  have args (a b : Fact TheoryTerm) (same : a.args = b.args) (θ : GSubst FV PV) :
      (a.inst E θ).args = (b.inst E θ).args := by
    simp only [Fact.inst,same]
  have chain : (ep.2.inst E τ3).args = (p.inst E σ).args := by
    rw [e3,args R[0].premises[0] R[0].conclusions[0] (by decide) τ2,e2,
      args R[1].premises[0] R[1].conclusions[0] (by decide) τ1,e1]
  refine ⟨ep,List.mem_filter.mpr ⟨hep,?_⟩,τ3,j3,by omega,f3,chain⟩
  exact tagSig.fits [tag label] chain (by simpa using seen)

end BLE_SC_JW_NC_PE_OOB.Channel
