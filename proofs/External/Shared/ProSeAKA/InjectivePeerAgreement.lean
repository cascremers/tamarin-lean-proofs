import External.Shared.ProSeAKA.CompletionKeys

namespace CorpusLarge.Prose.PeerAgreement
open Tamarin.Semantics Derivation
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive UniqueField | identifier | key (k : TrafficField)
def UniqueField.field : UniqueField → Field | .identifier => .sessionId | .key k => k.field
def UniqueField.variableName : UniqueField → String | .identifier => "KsessID" | .key k => k.variableName

private theorem commitPayload (m : Variant) (d : Side) (g : UniqueField) (σ : GSubst FV PV) :
    ((committed m d g.field).inst m.equations σ).args[2]? =
      some (m.cls (AgreementEvents.data d.name d.other.name (tag m g.field) (v σ g.variableName))) := by
  cases g with
  | identifier => cases m <;> cases d <;> rfl
  | key k => cases m <;> cases d <;> cases k <;> rfl

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
private theorem completion (d : Side) (g : UniqueField) {a b k : M} {t}
    (seen : ex.trace.actionOccursAt (row "Commit" [m.cls a,m.cls b,m.cls (AgreementEvents.data d.name d.other.name (tag m g.field) k)]) t) :
    ∃ i σ, Execution.Fired m.theory ex i (finishRule m d) σ ∧ t = ((i+1 : Nat) : Rat) ∧ m.cls (v σ g.variableName) = m.cls k := by
  obtain ⟨ep,he,i,σ,finish,time,args⟩ := AgreementEvents.captureData (m := m) valid _ _ _ seen
  rw [sourceSite] at he
  obtain rfl := List.mem_singleton.mp he
  have payload := Option.some.inj ((commitPayload m d g σ).symm.trans (col args 2))
  exact ⟨i,σ,finish,time,(AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m payload).2).2).2⟩

include valid in
theorem uniqueCommit (d : Side) (g : UniqueField) (clean : NoChannelLeak m ex) {a b a' b' k : M} {t u}
    (one : ex.trace.actionOccursAt (row "Commit" [m.cls a,m.cls b,m.cls (AgreementEvents.data d.name d.other.name (tag m g.field) k)]) t)
    (two : ex.trace.actionOccursAt (row "Commit" [m.cls a',m.cls b',m.cls (AgreementEvents.data d.name d.other.name (tag m g.field) k)]) u) : u = t := by
  obtain ⟨i,σ,left,rfl,ka⟩ := completion valid d g one
  obtain ⟨j,τ,right,rfl,kb⟩ := completion valid d g two
  have eq := kb.trans ka.symm
  have indices : j = i := by
    cases g with
    | identifier => exact uniqueId valid d right left eq
    | key k => exact uniqueTraffic valid d k clean right left eq
  rw [indices]

end CorpusLarge.Prose.PeerAgreement
