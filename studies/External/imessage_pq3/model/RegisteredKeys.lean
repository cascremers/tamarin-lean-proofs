import External.imessage_pq3.model.SignedPackets

namespace iMessagePQ3.RegisteredKeys
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets
open SessionEvents (T R Q)
set_option maxHeartbeats 1000000

inductive Step where | send (kind : Send) | receive (kind : Receive)

def Step.rule : Step → Rule | .send s => s.rule | .receive k => k.rule
def Step.secrets : Step → Fact TheoryTerm | .send s => s.secrets | .receive k => k.secrets
def Step.chain (k : Step) := k.secrets.args[5]?.getD (.pub "")
def Step.key : Step → TheoryTerm | .send s => s.key | .receive k => k.key
def Step.root (k : Step) := k.secrets.args[4]?.getD (.pub "")

theorem keyForm (k : Step) (σ : GSubst FV PV) : k.key.inst σ = .app "hkdf" [k.chain.inst σ,lit "msg_key"] := by
  cases k with
  | send s => cases s <;> rfl
  | receive r => cases r <;> rfl

theorem message {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (leak : Execution.Fired T ex i R[10] σ) :
    ∃ k : Step, ∃ τ j, j < i ∧ Execution.Fired T ex j k.rule τ ∧
      cls (pub σ "A") = cls (pub τ "Me") ∧ cls (msg σ "mk") = cls (k.key.inst τ) := by
  obtain ⟨ep,he,τ,j,lt,src,e⟩ := leak.origin valid R[10].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[6]),(R[13],R[13].conclusions[3]),(R[14],R[14].conclusions[3]),(R[15],R[15].conclusions[2]),(R[18],R[18].conclusions[6]),(R[19],R[19].conclusions[6]),(R[20],R[20].conclusions[3]),(R[21],R[21].conclusions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.send .start,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .symmetric,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .start,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .symmetric,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .withKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .withoutKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .withoutKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .withKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩

theorem chain {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (leak : Execution.Fired T ex i R[9] σ) :
    ∃ k : Step, ∃ τ j, j < i ∧ Execution.Fired T ex j k.rule τ ∧
      cls (pub σ "A") = cls (pub τ "Me") ∧ cls (msg σ "ck") = cls (k.chain.inst τ) := by
  obtain ⟨ep,he,τ,j,lt,src,e⟩ := leak.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[5]),(R[13],R[13].conclusions[2]),(R[14],R[14].conclusions[2]),(R[15],R[15].conclusions[1]),(R[18],R[18].conclusions[5]),(R[19],R[19].conclusions[5]),(R[20],R[20].conclusions[2]),(R[21],R[21].conclusions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.send .start,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .symmetric,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .start,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .symmetric,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .withKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.send .withoutKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .withoutKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩
  · exact ⟨.receive .withKem,τ,j,lt,src,(Option.some.inj (field e 2)).symm,(Option.some.inj (field e 3)).symm⟩


end iMessagePQ3.RegisteredKeys
