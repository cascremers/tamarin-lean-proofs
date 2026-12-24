import External.imessage_pq3.model.KemAgreement
import External.imessage_pq3.model.KemRatchet

namespace iMessagePQ3.RootPhases
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews RegisteredKeys
open SessionEvents (T R Q row)
open RatchetKeys (Material)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Phase where | firstSend | firstRecv | newSend | keepSend | keepRecv | newRecv
def Phase.step : Phase → Step
  | .firstSend => .send .start
  | .firstRecv => .receive .start
  | .newSend => .send .withKem
  | .keepSend => .send .withoutKem
  | .keepRecv => .receive .withoutKem
  | .newRecv => .receive .withKem
def Phase.material {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Phase) {i σ}
    (issue : Execution.Fired T ex i k.step.rule σ) : Material := match k with
  | .firstSend => RatchetKeys.material12 (issue.firingAt valid)
  | .firstRecv => RatchetKeys.material14 (issue.firingAt valid)
  | .newSend => RatchetKeys.material18 (issue.firingAt valid)
  | .keepSend => RatchetKeys.material19 (issue.firingAt valid)
  | .keepRecv => RatchetKeys.material20 (issue.firingAt valid)
  | .newRecv => RatchetKeys.material21 (issue.firingAt valid)
def Phase.secret (k : Phase) (σ : GSubst FV PV) (i : Nat) := (k.step.secrets.args[i]?.getD (.pub "")).inst σ
theorem Phase.root {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Phase) {i σ}
    (issue : Execution.Fired T ex i k.step.rule σ) : k.step.root.inst σ = (RatchetKeys.left (k.material valid issue).seed).term := by
  cases k <;> rfl

theorem Phase.history {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Phase) {i σ} (issue : Execution.Fired T ex i k.step.rule σ) :
    KemRatchet.History (cls (k.step.root.inst σ)) (cls (k.secret σ 2)) := by
  cases k with
  | firstSend => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[12].actions[9] (List.getElem_mem ..))
  | firstRecv => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[14].actions[16] (List.getElem_mem ..))
  | newSend => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[18].actions[7] (List.getElem_mem ..))
  | keepSend => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[19].actions[7] (List.getElem_mem ..))
  | keepRecv => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[20].actions[12] (List.getElem_mem ..))
  | newRecv => exact KemRatchet.fromKeys (tr := ex.trace) ⟨⟨ex,valid,rfl⟩,adm⟩ ((issue.firingAt valid).action R[21].actions[13] (List.getElem_mem ..))

theorem registered {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (leak : Execution.Fired T ex i R[8] σ) :
    ∃ k : Phase, ∃ τ j, Execution.Fired T ex j k.step.rule τ ∧ cls (pub σ "A") = cls (pub τ "Me") ∧
      cls (msg σ "rk") = cls (k.step.root.inst τ) ∧ cls (msg σ "kemSS") = cls (k.secret τ 2) := by
  obtain ⟨ep,he,τ,j,_,gen,eq⟩ := leak.origin valid R[8].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[4]),(R[14],R[14].conclusions[1]),(R[18],R[18].conclusions[4]),(R[19],R[19].conclusions[4]),(R[20],R[20].conclusions[1]),(R[21],R[21].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.firstSend,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩
  · exact ⟨.firstRecv,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩
  · exact ⟨.newSend,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩
  · exact ⟨.keepSend,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩
  · exact ⟨.keepRecv,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩
  · exact ⟨.newRecv,τ,j,gen,(Option.some.inj (field eq 2)).symm,(Option.some.inj (field eq 4)).symm,(Option.some.inj (field eq 3)).symm⟩

end iMessagePQ3.RootPhases
