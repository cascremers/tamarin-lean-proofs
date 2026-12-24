import External.Shared.ProSeAKA.HomeAgreement

namespace CorpusLarge.Prose.HomeAgreement
open Tamarin.Semantics Derivation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def actorName : Side → String | .remote => "supi" | .home => "idHN"
def actor (d : Side) : TheoryTerm := .var ⟨actorName d,.fresh⟩

private theorem identities (m : Variant) (d : Side) :
    ∀ ep ∈ AgreementEvents.Candidate m d.name d.other.name none,
      ep.1 = finishRule m d ∧ ep.2.args[0]? = some (actor d) ∧ ep.2.args[1]? = some (actor d.other) := by
  intro ep he
  cases m <;> cases d
  · let r := Variant.cp.theory.rules[36]
    change ep ∈ [(r,r.actions[19]),(r,r.actions[20]),(r,r.actions[21]),(r,r.actions[22]),(r,r.actions[23])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  · let r := Variant.cp.theory.rules[38]
    change ep ∈ [(r,r.actions[6]),(r,r.actions[7]),(r,r.actions[8]),(r,r.actions[9]),(r,r.actions[10])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  · let r := Variant.up.theory.rules[26]
    change ep ∈ [(r,r.actions[19]),(r,r.actions[20]),(r,r.actions[21]),(r,r.actions[22]),(r,r.actions[23])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  · let r := Variant.up.theory.rules[28]
    change ep ∈ [(r,r.actions[1]),(r,r.actions[2]),(r,r.actions[3]),(r,r.actions[4]),(r,r.actions[5])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

private theorem identityAt {m : Variant} {f : Fact TheoryTerm} {k : Nat} {d : Side} {σ : GSubst FV PV}
    (raw : f.args[k]? = some (actor d)) : (f.inst m.equations σ).args[k]? = some (m.cls ((actor d).inst σ)) := by
  change (f.args.map _)[k]? = _
  rw [List.getElem?_map,raw]
  rfl

private theorem payload (m : Variant) (d : Side) (σ : GSubst FV PV) :
    ((committed m d .subscriber).inst m.equations σ).args =
      [m.cls ((actor d).inst σ),m.cls ((actor d.other).inst σ),
       m.cls (AgreementEvents.data d.name d.other.name (tag m .subscriber) (fr σ "supi"))] := by
  cases m <;> cases d <;> rfl

theorem weak {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (d : Side) (clean : NoChannelLeak m ex) {x y z : M} {t}
    (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (AgreementEvents.message d.name d.other.name z)]) t)
    (absent : ¬ AgreementEvents.Compromised m ex t) :
    ∃ w : M, w.Built m.theory.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls w]) u := by
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := AgreementEvents.capture (m := m) valid _ _ seen
  obtain ⟨r,a,b⟩ := identities m d ep he
  have act : m.cls ((actor d).inst σ) = m.cls x := Option.some.inj ((identityAt (m := m) (σ := σ) a).symm.trans (col args 0))
  have peer : m.cls ((actor d.other).inst σ) = m.cls y := Option.some.inj ((identityAt (m := m) (σ := σ) b).symm.trans (col args 1))
  rw [r] at finish
  obtain ⟨_,τ,_,send,same⟩ := origin valid d .subscriber finish clean (quietAt valid d finish absent)
  have run := (send.firingAt valid).action (running m d .subscriber) (runningMem m d .subscriber)
  have eq : (running m d .subscriber).inst m.equations τ = row "Running" ((running m d .subscriber).inst m.equations τ).args := by
    cases m <;> cases d <;> rfl
  rw [eq,same,payload,act,peer] at run
  refine ⟨_,?_,_,run⟩
  cases m <;> cases d
  · exact Variant.cp.theory.built_term (by intro h; contradiction) finish.sorted (committed .cp .remote .subscriber).args[2] (by decide +kernel)
  · exact Variant.cp.theory.built_term (by intro h; contradiction) finish.sorted (committed .cp .home .subscriber).args[2] (by decide +kernel)
  · exact Variant.up.theory.built_term (by intro h; contradiction) finish.sorted (committed .up .remote .subscriber).args[2] (by decide +kernel)
  · exact Variant.up.theory.built_term (by intro h; contradiction) finish.sorted (committed .up .home .subscriber).args[2] (by decide +kernel)

end CorpusLarge.Prose.HomeAgreement
