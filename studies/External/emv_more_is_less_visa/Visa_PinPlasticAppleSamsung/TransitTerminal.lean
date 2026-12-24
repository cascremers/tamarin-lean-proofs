import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.TerminalRequirements
import TamarinDyLean.ProtocolProofs.FreshDetermines
namespace Visa_PinPlasticAppleSamsung.TransitTerminal
open Tamarin.Semantics GroundExecution CardAccounts
set_option maxHeartbeats 6000000

abbrev Single (ex : Exe) := ∀ t u, ex.trace.actionOccursAt (row "ExecOnce" [cls (lit "Create_Terminal")]) t →
  ex.trace.actionOccursAt (row "ExecOnce" [cls (lit "Create_Terminal")]) u → t = u

def Created (ex : Exe) (mode : Q) : Prop :=
  ∃ σ i, Execution.Fired T ex i R[6] σ ∧ cls (v σ "mccType") = mode

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem created {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Terminal") {mode} (field : (p.inst E σ).args[1]? = some mode) : Created ex mode := by
  obtain ⟨ep,he,τ,j,_,step,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[6],R[6].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,step,Option.some.inj ((col eq 1).trans field)⟩

include valid in
theorem transit {term t} (poll : ex.trace.actionOccursAt (row "TerminalSendsWUPA" [term,cls (lit "someMagic")]) t) :
    Created ex (cls (lit "transit")) := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid poll
  change ep ∈ [(R[9],R[9].actions[0]),(R[10],R[10].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact created valid fire R[9].premises[0] (List.getElem_mem ..) rfl rfl
  · exact (distinctFreeMessages (lit "noMagic") (lit "someMagic") (by decide) (by decide) (by decide) (Option.some.inj (col eq 1))).elim

include valid in
private theorem sameMode (once : Single ex) {m n} (left : Created ex m) (right : Created ex n) : m = n := by
  obtain ⟨σ,i,f,h⟩ := left
  obtain ⟨τ,j,g,k⟩ := right
  have time := once _ _ ((f.firingAt valid).action R[6].actions[2] (List.getElem_mem ..))
    ((g.firingAt valid).action R[6].actions[2] (List.getElem_mem ..))
  have a := (f.firingAt valid).action R[6].actions[0] (List.getElem_mem ..)
  rw [time] at a
  have eq := Theory.sameTimeAction ⟨ex,valid,rfl⟩ "TerminalCreated" (by decide +kernel) rfl rfl a
    ((g.firingAt valid).action R[6].actions[0] (List.getElem_mem ..))
  exact h.symm.trans ((Option.some.inj (col eq 1)).trans k)

def Offline (pd : Q) : Prop :=
  ∃ flag amount nonce : M, pd = cls (pair (pair flag (lit "onlineOffline")) (pair amount nonce))

include valid in
theorem received (once : Single ex) (trans : Created ex (cls (lit "transit"))) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Recv")
    {pd tail : M} (packet : (p.inst E σ).args[3]? = some (cls (pair pd tail))) : Offline (cls pd) := by
  apply TerminalRequirements.fromRunning valid Offline _ fire p mem name packet
  intro i r σ fire p mem name x field
  obtain ⟨ep,he,τ,j,_,step,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[14],R[14].conclusions[1]),(R[15],R[15].conclusions[1]),(R[16],R[16].conclusions[1]),(R[17],R[17].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨_,_,_,(Option.some.inj ((col eq 1).trans field)).symm⟩
  · exact ⟨_,_,_,(Option.some.inj ((col eq 1).trans field)).symm⟩
  · have retail := created valid step R[16].premises[2] (List.getElem_mem ..) rfl (rfl (a := some (cls (lit "retail"))))
    exact (distinctFreeMessages (lit "retail") (lit "transit") (by decide) (by decide) (by decide) (sameMode valid once retail trans)).elim
  · have retail := created valid step R[17].premises[2] (List.getElem_mem ..) rfl (rfl (a := some (cls (lit "retail"))))
    exact (distinctFreeMessages (lit "retail") (lit "transit") (by decide) (by decide) (by decide) (sameMode valid once retail trans)).elim

end Visa_PinPlasticAppleSamsung.TransitTerminal
