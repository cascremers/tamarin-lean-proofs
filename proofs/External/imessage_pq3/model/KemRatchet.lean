import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.KemRatchet
open Tamarin.Semantics GroundExecution SessionIndex RatchetKeys
private abbrev R := sourceTheory.rules
private abbrev zero := cls (.pub "0".toUTF8)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

/-- A nonzero KEM input replaces the stored secret. A zero input leaves it
inherited from the previous root. -/
inductive History : Q → Q → Prop where
  | replace (m : Material) (nz : cls m.kem.term ≠ zero) : History (cls (left m.seed).term) (cls m.kem.term)
  | inheritKey (m : Material) (z : cls m.kem.term = zero) {k : Q} (prior : History (cls m.previous.term) k) :
    History (cls (left m.seed).term) k

theorem History.functional {a b k l} (ha : History a k) (hb : History b l) (same : a = b) : k = l := by
  induction ha generalizing b l with
  | replace m nz =>
    cases hb with
    | replace n nz' => exact (Material.sameInputs same).2
    | inheritKey n z _ => exact (nz ((Material.sameInputs same).2.trans z)).elim
  | inheritKey m z prior ih =>
    cases hb with
    | replace n nz => exact (nz ((Material.sameInputs same).2.symm.trans z)).elim
    | inheritKey n z' prev => exact ih prev (Material.sameInputs same).1

private theorem freshNonzero {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ) :
    cls (σ ⟨"kemSS",.fresh⟩) ≠ zero := by
  obtain ⟨k,same⟩ := fire.sorted ⟨"kemSS",.fresh⟩
  rw [same]
  intro eq
  let ok : TamarinDyLean.SigOK sourceTheory.sig :=
    .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  have bad := ok.respects TamarinDyLean.inj_id eq
  rw [TamarinDyLean.vl_fresh,TamarinDyLean.vl_pub,TamarinDyLean.pvOf_of_nat (rfl : sourceTheory.sig.nat = true)] at bad
  exact ok.bytes.embedding.fv_pv _ _ bad

private theorem checkedNonzero {tr : Trace FV PV E} (adm : sourceTheory.IsAdmissibleTrace tr)
    {t : Rat} (v : V) (seen : tr.actionOccursAt ⟨"Neq",false,[cls v.term,zero]⟩ t) : cls v.term ≠ zero := by
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 iMessagePQ3.Neq.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 1) (by decide))
  exact fun eq => law θ b.sorted v.term v.built (.pub "0".toUTF8) (.pub _) t seen (Msg.cls_eq_iff.mp eq)

private abbrev stateHistory (f : GFact FV PV E) := History (f.args[13]?.getD (cls one)) (f.args[11]?.getD (cls one))

private theorem priorHistory {tr : Trace FV PV E} (adm : sourceTheory.IsAdmissibleTrace tr)
    {t r σ} (fire : FiringAt sourceTheory tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (h : p.name = "Session") :
    ∃ u, u < t ∧ stateHistory (p.inst E σ) := by
  apply fire.tracked_premise ["Session"] (fun _ f => stateHistory f) _ p hp (by simp [h])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .replace (material12 current) (freshNonzero current)
  · obtain ⟨_,_,prior⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    exact prior
  · exact .replace (material14 current) (checkedNonzero adm (material14 current).kem (current.action R[14].actions[3] (List.getElem_mem ..)))
  · obtain ⟨_,_,prior⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact prior
  · exact .replace (material18 current) (freshNonzero current)
  · obtain ⟨_,_,prior⟩ := ih R[19].premises[3] (List.getElem_mem ..) (by decide +kernel)
    exact .inheritKey (material19 current) rfl prior
  · obtain ⟨_,_,prior⟩ := ih R[20].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact .inheritKey (material20 current) rfl prior
  · exact .replace (material21 current) (checkedNonzero adm (material21 current).kem (current.action R[21].actions[3] (List.getElem_mem ..)))

theorem fromKeys {tr : Trace FV PV E} (adm : sourceTheory.IsAdmissibleTrace tr) {t args}
    (seen : tr.actionOccursAt ⟨"KeysUsed",false,args⟩ t) :
    History (args[9]?.getD (cls one)) (args[7]?.getD (cls one)) := by
  obtain ⟨ep,he,σ,current,same⟩ := sourceTheory.firing_of_action adm.1 seen
  have fields := congrArg Fact.args same
  change _ = args at fields
  rw [← fields]
  change ep ∈ [(R[12],R[12].actions[9]), (R[13],R[13].actions[5]), (R[14],R[14].actions[16]), (R[15],R[15].actions[9]), (R[18],R[18].actions[7]), (R[19],R[19].actions[7]), (R[20],R[20].actions[12]), (R[21],R[21].actions[13])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .replace (material12 current) (freshNonzero current)
  · obtain ⟨_,_,prior⟩ := priorHistory adm current R[13].premises[2] (List.getElem_mem ..) rfl
    exact prior
  · exact .replace (material14 current) (checkedNonzero adm (material14 current).kem (current.action R[14].actions[3] (List.getElem_mem ..)))
  · obtain ⟨_,_,prior⟩ := priorHistory adm current R[15].premises[1] (List.getElem_mem ..) rfl
    exact prior
  · exact .replace (material18 current) (freshNonzero current)
  · obtain ⟨_,_,prior⟩ := priorHistory adm current R[19].premises[3] (List.getElem_mem ..) rfl
    exact .inheritKey (material19 current) rfl prior
  · obtain ⟨_,_,prior⟩ := priorHistory adm current R[20].premises[1] (List.getElem_mem ..) rfl
    exact .inheritKey (material20 current) rfl prior
  · exact .replace (material21 current) (checkedNonzero adm (material21 current).kem (current.action R[21].actions[3] (List.getElem_mem ..)))

end iMessagePQ3.KemRatchet
