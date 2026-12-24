import External.wireguard_autotam.wg_auto_source.NetworkFields

namespace Wireguard.NetworkFields
open Tamarin.Semantics StaticDH DHObservation

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem createStatic {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[0] σ) (pre : values ex σ (input rules[0])) : values ex σ (output rules[0]) := by
  intro t ht
  change t ∈ [rules[0].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact publicShare fire "dh_ltk"

private theorem revealStatic {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[1] σ) (pre : values ex σ (input rules[1])) : values ex σ (output rules[1]) := by
  have h0 : Public (view ex (cls (σ ⟨"dh_ltk",.fresh⟩))) := revealedPublic valid fire
  intro t ht
  change t ∈ [rules[1].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem startInitiator {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[2] σ) (pre : values ex σ (input rules[2])) : values ex σ (output rules[2]) := by
  have h0 : Public (view ex (cls (σ ⟨"sidI",.fresh⟩))) := freshPublic valid fire ⟨"sidI",.fresh⟩ rfl (by decide +kernel) (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"timestamp",.pub⟩))) := publicVar fire "timestamp"
  intro t ht
  change t ∈ [rules[2].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  repeat' first
    | exact namePublic
    | exact h0
    | exact publicShare fire "i_ephemeral_private"
    | exact publicShare fire "sk_i"
    | exact zeroPublic
    | exact h1
    | apply pairPublic

private theorem acceptResponse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[3] σ) (pre : values ex σ (input rules[3])) : values ex σ (output rules[3]) := by
  have h0 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[3].premises[2].args[0] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"r_sender_index",.msg⟩))) := fun p => pre rules[3].premises[1].args[0] (by decide +kernel) (true :: true :: true :: true :: false :: p)
  intro t ht
  change t ∈ [rules[3].conclusions[0].args[5], rules[3].conclusions[0].args[9]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact h1

private theorem prepareMessage {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[4] σ) (pre : values ex σ (input rules[4])) : values ex σ (output rules[4]) := by
  have h0 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[4].premises[0].args[5] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"sending_key_counter",.pub⟩))) := publicVar fire "sending_key_counter"
  have h2 : Public (view ex (cls (σ ⟨"r_sender_index",.msg⟩))) := pre rules[4].premises[0].args[9] (by decide +kernel)
  intro t ht
  change t ∈ [rules[4].conclusions[0].args[5], rules[4].conclusions[0].args[8], rules[4].conclusions[0].args[9]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private theorem sendMessage {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[5] σ) (pre : values ex σ (input rules[5])) : values ex σ (output rules[5]) := by
  have h0 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[5].premises[0].args[5] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"r_sender_index",.msg⟩))) := pre rules[5].premises[0].args[9] (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"sending_key_counter",.msg⟩))) := pre rules[5].premises[0].args[8] (by decide +kernel)
  have h3 : Public (view ex (cls (σ ⟨"message",.msg⟩))) := pre rules[5].premises[1].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[5].conclusions[0].args[0], rules[5].conclusions[1].args[0], rules[5].conclusions[2].args[5], rules[5].conclusions[2].args[9]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (h1) (pairPublic (h2) (pairPublic (h3) (zeroPublic)))))))
  · exact h0
  · exact h1

private theorem nextMessage {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[7] σ) (pre : values ex σ (input rules[7])) : values ex σ (output rules[7]) := by
  have h0 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[7].premises[0].args[5] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"sending_key_counter",.pub⟩))) := publicVar fire "sending_key_counter"
  have h2 : Public (view ex (cls (σ ⟨"r_sender_index",.msg⟩))) := pre rules[7].premises[0].args[9] (by decide +kernel)
  intro t ht
  change t ∈ [rules[7].conclusions[0].args[5], rules[7].conclusions[0].args[8], rules[7].conclusions[0].args[9]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private theorem startResponder {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[8] σ) (pre : values ex σ (input rules[8])) : values ex σ (output rules[8]) := by
  have h0 : Public (view ex (cls (σ ⟨"sidR",.fresh⟩))) := freshPublic valid fire ⟨"sidR",.fresh⟩ rfl (by decide +kernel) (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[8].premises[7].args[0] (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"I",.msg⟩))) := fun p => pre rules[8].premises[6].args[0] (by decide +kernel) (true :: true :: true :: true :: false :: p)
  intro t ht
  change t ∈ [rules[8].conclusions[0].args[4], rules[8].conclusions[0].args[12], rules[8].conclusions[0].args[15]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private theorem sendResponse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[9] σ) (pre : values ex σ (input rules[9])) : values ex σ (output rules[9]) := by
  have h0 : Public (view ex (cls (σ ⟨"src_addr",.msg⟩))) := pre rules[9].premises[0].args[12] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"sidR",.fresh⟩))) := pre rules[9].premises[0].args[4] (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"I",.msg⟩))) := pre rules[9].premises[0].args[15] (by decide +kernel)
  intro t ht
  change t ∈ [rules[9].conclusions[0].args[0], rules[9].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (h1) (pairPublic (h2) (pairPublic (publicShare fire "r_ephemeral_private") (pairPublic (zeroPublic) (pairPublic (zeroPublic) (namePublic)))))))))

private theorem outbound {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[13] σ) (pre : values ex σ (input rules[13])) : values ex σ (output rules[13]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[13].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[13].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem inbound {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[14] σ) (pre : values ex σ (input rules[14])) : values ex σ (output rules[14]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[14].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[14].conclusions[0].args[0], rules[14].actions[0].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact h0

private theorem freshKnowledge {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[15] σ) (pre : values ex σ (input rules[15])) : values ex σ (output rules[15]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.fresh⟩))) := freshPublic valid fire ⟨"x",.fresh⟩ rfl (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[15].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem publicKnowledge {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[16] σ) (pre : values ex σ (input rules[16])) : values ex σ (output rules[16]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.pub⟩))) := publicVar fire "x"
  intro t ht
  change t ∈ [rules[16].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem deduction {ex : Exe} (f : Tamarin.Semantics.FunSym) (σ : GSubst FV PV)
    (pre : values ex σ (input (appKRule f))) : values ex σ (output (appKRule f)) := by
  let ts : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  intro t ht
  change t ∈ [.app f.name ts] at ht
  obtain rfl := List.mem_singleton.mp ht
  rw [Term.inst_app]
  change Public (operation f.name ((model (selected ex)).evalList (ts.map (Term.inst σ))))
  rw [EquationModel.evalList_eq_map]
  apply publicOperation
  intro x hx
  obtain ⟨msg,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp hm
  apply pre t
  apply List.mem_flatMap.mpr
  refine ⟨⟨"K",true,[t]⟩,List.mem_map_of_mem (f := fun z : TheoryTerm => (⟨"K",true,[z]⟩ : Fact TheoryTerm)) member,?_⟩
  exact List.mem_singleton_self _

private theorem preserves {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) :
    ∀ p ∈ r.conclusions ++ r.actions, safe ex (p.inst E σ) := by
  apply outputSafe
  by_cases empty : output r = []
  · simp [values,empty]
  have active : r ∈ rules.filter (fun r => !(output r).isEmpty) :=
    List.mem_filter.mpr ⟨member,by simpa using empty⟩
  change r ∈ [rules[0],rules[1],rules[2],rules[3],rules[4],rules[5],rules[7],rules[8],
    rules[9],rules[13],rules[14],rules[15],rules[16]] ++ T.sig.funs.map appKRule at active
  rcases List.mem_append.mp active with active | app
  case inr =>
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact deduction f σ (inputValues pre)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact createStatic valid fire (inputValues pre)
  · exact revealStatic valid fire (inputValues pre)
  · exact startInitiator valid fire (inputValues pre)
  · exact acceptResponse valid fire (inputValues pre)
  · exact prepareMessage valid fire (inputValues pre)
  · exact sendMessage valid fire (inputValues pre)
  · exact nextMessage valid fire (inputValues pre)
  · exact startResponder valid fire (inputValues pre)
  · exact sendResponse valid fire (inputValues pre)
  · exact outbound valid fire (inputValues pre)
  · exact inbound valid fire (inputValues pre)
  · exact freshKnowledge valid fire (inputValues pre)
  · exact publicKnowledge valid fire (inputValues pre)

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    safe ex (p.inst E σ) := fire.premise_invariant valid (safe ex) (preserves valid) p hp

theorem network {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {x : Q} {t}
    (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Public (view ex x) := by
  have invariant := Execution.valid_action_invariant valid (safe ex) (preserves valid) seen
  exact invariant x (List.mem_singleton_self _)

end Wireguard.NetworkFields
