import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.HandshakeSecrets
import TamarinDyLean.ProtocolProofs.ColumnInvariant

namespace spdm_pk_auth.HandshakeNetwork
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets DHObservation

abbrev cols : Exposure.Columns := [("AppDataKey",[6]),("Cert",[2]),("Device",[1,2,3]),("In",[0]),("K",[0]),("KeyExchangeInit",[6]),("Out",[0]),("StateInit",[3,5]),("StateResp",[5])]
abbrev input := ColumnInvariant.inputs cols
abbrev output := ColumnInvariant.outputs cols
abbrev values (ex : Exe) := ColumnInvariant.Values (fun x => Public (view ex x))
abbrev safe (ex : Exe) := ColumnInvariant.Holds cols (fun x => Public (view ex x))

private theorem firstMarked {x : View} (h : Public x) : Public (combine x zero) :=
  fun _ => ⟨rfl,by change (marked x || false) = false; simp [marked,(h []).2]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem CreateRootCert {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[0] σ) (_pre : values ex σ (input rules[0])) : values ex σ (output rules[0]) := by
  intro t ht
  change t ∈ [rules[0].conclusions[2].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact zeroPublic

private theorem createDevice {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[1] σ) (pre : values ex σ (input rules[1])) : values ex σ (output rules[1]) := by
  have h0 : Public (view ex (cls (σ ⟨"v1",.msg⟩))) := fun p => pre rules[1].premises[3].args[0] (by decide +kernel) (false :: p)
  have h1 : Public (view ex (cls (σ ⟨"v2",.msg⟩))) := fun p => pre rules[1].premises[3].args[0] (by decide +kernel) (true :: p)
  have h2 : Public (view ex (cls (σ ⟨"capabilities",.msg⟩))) := pre rules[1].premises[1].args[0] (by decide +kernel)
  have h3 : Public (view ex (cls (σ ⟨"a1",.msg⟩))) := fun p => pre rules[1].premises[4].args[0] (by decide +kernel) (false :: p)
  have h4 : Public (view ex (cls (σ ⟨"a2",.msg⟩))) := fun p => pre rules[1].premises[4].args[0] (by decide +kernel) (true :: p)
  have h5 : Public (view ex (cls (σ ⟨"oid",.fresh⟩))) := by
    apply freshPublic fire ⟨"oid",.fresh⟩ rfl
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"oid",.fresh⟩) (.var ⟨"newPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "StartKeyExchange" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"oid",.fresh⟩) (.var ⟨"respPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "SendKEResponse" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[1].conclusions[0].args[1], rules[1].conclusions[0].args[2], rules[1].conclusions[0].args[3], rules[1].conclusions[2].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact pairPublic (h0) (h1)
  · exact h2
  · exact pairPublic (h3) (h4)
  · exact h5

private theorem sharePK {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[3] σ) (_pre : values ex σ (input rules[3])) : values ex σ (output rules[3]) := by
  intro t ht
  change t ∈ [rules[3].conclusions[3].args[0], rules[3].conclusions[4].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact zeroPublic
  · exact zeroPublic

private theorem A_getCertHonest {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[4] σ) (_pre : values ex σ (input rules[4])) : values ex σ (output rules[4]) := by
  intro t ht
  change t ∈ [rules[4].conclusions[2].args[2], rules[4].conclusions[3].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact zeroPublic
  · exact pairPublic (zeroPublic) (zeroPublic)

private theorem I_Version_FirstRequest {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[5] σ) (pre : values ex σ (input rules[5])) : values ex σ (output rules[5]) := by
  have h0 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := pre rules[5].premises[0].args[1] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := pre rules[5].premises[0].args[2] (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := pre rules[5].premises[0].args[3] (by decide +kernel)
  intro t ht
  change t ∈ [rules[5].conclusions[0].args[3], rules[5].conclusions[0].args[5], rules[5].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact namePublic
  · exact pairPublic (h0) (pairPublic (h1) (h2))
  · exact pairPublic (namePublic) (namePublic)

private theorem R_Version_FirstResponse {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[6] σ) (pre : values ex σ (input rules[6])) : values ex σ (output rules[6]) := by
  have h0 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := pre rules[6].premises[0].args[1] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := pre rules[6].premises[0].args[2] (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := pre rules[6].premises[0].args[3] (by decide +kernel)
  intro t ht
  change t ∈ [rules[6].conclusions[0].args[5], rules[6].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact pairPublic (h0) (pairPublic (h1) (h2))
  · exact pairPublic (namePublic) (h0)

private theorem I_Capabilities_Request {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[7] σ) (pre : values ex σ (input rules[7])) : values ex σ (output rules[7]) := by
  have h0 : Public (view ex (cls (σ ⟨"vx",.msg⟩))) := pre rules[7].premises[2].args[0] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := fun p => pre rules[7].premises[0].args[5] (by decide +kernel) (false :: p)
  have h2 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := fun p => pre rules[7].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h3 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := fun p => pre rules[7].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  intro t ht
  change t ∈ [rules[7].conclusions[0].args[3], rules[7].conclusions[0].args[5], rules[7].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact pairPublic (h1) (pairPublic (h2) (h3))
  · exact pairPublic (namePublic) (pairPublic (h0) (h2))

private theorem R_Capabilities_Response {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[8] σ) (pre : values ex σ (input rules[8])) : values ex σ (output rules[8]) := by
  have h0 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := fun p => pre rules[8].premises[0].args[5] (by decide +kernel) (false :: p)
  have h1 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := fun p => pre rules[8].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h2 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := fun p => pre rules[8].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  have h3 : Public (view ex (cls (σ ⟨"vx",.msg⟩))) := fun p => pre rules[8].premises[1].args[0] (by decide +kernel) (true :: false :: p)
  intro t ht
  change t ∈ [rules[8].conclusions[0].args[5], rules[8].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact pairPublic (h0) (pairPublic (h1) (h2))
  · exact pairPublic (namePublic) (pairPublic (h3) (h1))

private theorem I_Algorithms_Request {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[9] σ) (pre : values ex σ (input rules[9])) : values ex σ (output rules[9]) := by
  have h0 : Public (view ex (cls (σ ⟨"vx",.msg⟩))) := fun p => pre rules[9].premises[1].args[0] (by decide +kernel) (true :: false :: p)
  have h1 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := fun p => pre rules[9].premises[0].args[5] (by decide +kernel) (false :: p)
  have h2 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := fun p => pre rules[9].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h3 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := fun p => pre rules[9].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  intro t ht
  change t ∈ [rules[9].conclusions[0].args[3], rules[9].conclusions[0].args[5], rules[9].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact pairPublic (h1) (pairPublic (h2) (h3))
  · exact pairPublic (namePublic) (pairPublic (h0) (h3))

private theorem R_Algorithms_Response {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[10] σ) (pre : values ex σ (input rules[10])) : values ex σ (output rules[10]) := by
  have h0 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := fun p => pre rules[10].premises[0].args[5] (by decide +kernel) (false :: p)
  have h1 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := fun p => pre rules[10].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h2 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := fun p => pre rules[10].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  have h3 : Public (view ex (cls (σ ⟨"vx",.msg⟩))) := fun p => pre rules[10].premises[1].args[0] (by decide +kernel) (true :: false :: p)
  have h4 : Public (view ex (cls (σ ⟨"ax",.msg⟩))) := pre rules[10].premises[2].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[10].conclusions[0].args[5], rules[10].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact pairPublic (h0) (pairPublic (h1) (h2))
  · exact pairPublic (namePublic) (pairPublic (h3) (h4))

private theorem I_Algorithms_ProcessResponse {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[11] σ) (pre : values ex σ (input rules[11])) : values ex σ (output rules[11]) := by
  have h0 : Public (view ex (cls (σ ⟨"vx",.msg⟩))) := fun p => pre rules[11].premises[1].args[0] (by decide +kernel) (true :: false :: p)
  have h1 : Public (view ex (cls (σ ⟨"V",.msg⟩))) := fun p => pre rules[11].premises[0].args[5] (by decide +kernel) (false :: p)
  have h2 : Public (view ex (cls (σ ⟨"C",.msg⟩))) := fun p => pre rules[11].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h3 : Public (view ex (cls (σ ⟨"A",.msg⟩))) := fun p => pre rules[11].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  intro t ht
  change t ∈ [rules[11].conclusions[0].args[3], rules[11].conclusions[0].args[5]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (h1) (pairPublic (h2) (h3))

private theorem I_Spawn_new_PK_Session {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[12] σ) (pre : values ex σ (input rules[12])) : values ex σ (output rules[12]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[12].premises[0].args[3] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"VI",.msg⟩))) := fun p => pre rules[12].premises[0].args[5] (by decide +kernel) (false :: p)
  have h2 : Public (view ex (cls (σ ⟨"CI",.msg⟩))) := fun p => pre rules[12].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h3 : Public (view ex (cls (σ ⟨"AI",.msg⟩))) := fun p => pre rules[12].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  intro t ht
  change t ∈ [rules[12].conclusions[0].args[3], rules[12].conclusions[0].args[5], rules[12].conclusions[1].args[6]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact pairPublic (h1) (pairPublic (h2) (h3))
  · exact h0

private theorem R_Spawn_new_PK_Session {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[13] σ) (pre : values ex σ (input rules[13])) : values ex σ (output rules[13]) := by
  have h0 : Public (view ex (cls (σ ⟨"VR",.msg⟩))) := fun p => pre rules[13].premises[0].args[5] (by decide +kernel) (false :: p)
  have h1 : Public (view ex (cls (σ ⟨"CR",.msg⟩))) := fun p => pre rules[13].premises[0].args[5] (by decide +kernel) (true :: false :: p)
  have h2 : Public (view ex (cls (σ ⟨"AR",.msg⟩))) := fun p => pre rules[13].premises[0].args[5] (by decide +kernel) (true :: true :: p)
  intro t ht
  change t ∈ [rules[13].conclusions[0].args[5]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (h0) (pairPublic (h1) (h2))

private theorem I_KE_Request {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[14] σ) (pre : values ex σ (input rules[14])) : values ex σ (output rules[14]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[14].premises[0].args[6] (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"initSessionId",.fresh⟩))) := by
    apply freshPublic fire ⟨"initSessionId",.fresh⟩ rfl
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"newPrivKey",.fresh⟩) (.var ⟨"initSessionId",.fresh⟩) 2 rfl (by decide +kernel)
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"initSessionId",.fresh⟩) (.var ⟨"respPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "SendKEResponse" (by decide +kernel) (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"nonce",.fresh⟩))) := by
    apply freshPublic fire ⟨"nonce",.fresh⟩ rfl
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"newPrivKey",.fresh⟩) (.var ⟨"nonce",.fresh⟩) 2 rfl (by decide +kernel)
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"nonce",.fresh⟩) (.var ⟨"respPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "SendKEResponse" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[14].conclusions[0].args[6], rules[14].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (pairPublic (h1) (pairPublic (h2) (publicShare fire "newPrivKey"))))

private theorem R_KE_Response {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[15] σ) (pre : values ex σ (input rules[15])) : values ex σ (output rules[15]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := fun p => pre rules[15].premises[5].args[0] (by decide +kernel) (true :: false :: p)
  have h1 : Public (view ex (cls (σ ⟨"respSessionId",.fresh⟩))) := by
    apply freshPublic fire ⟨"respSessionId",.fresh⟩ rfl
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"respSessionId",.fresh⟩) (.var ⟨"newPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "StartKeyExchange" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"respPrivKey",.fresh⟩) (.var ⟨"respSessionId",.fresh⟩) 4 rfl (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"respNonce",.fresh⟩))) := by
    apply freshPublic fire ⟨"respNonce",.fresh⟩ rfl
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"respNonce",.fresh⟩) (.var ⟨"newPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "StartKeyExchange" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"respPrivKey",.fresh⟩) (.var ⟨"respNonce",.fresh⟩) 4 rfl (by decide +kernel)
  intro t ht
  change t ∈ [rules[15].conclusions[1].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (namePublic) (pairPublic (h0) (pairPublic (h1) (pairPublic (namePublic) (pairPublic (h2) (pairPublic (publicShare fire "respPrivKey") (pairPublic (zeroPublic) (firstMarked (zeroPublic))))))))

private theorem I_KE_ProcessAndVerify {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[16] σ) (pre : values ex σ (input rules[16])) : values ex σ (output rules[16]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := fun p => pre rules[16].premises[1].args[0] (by decide +kernel) (true :: false :: p)
  intro t ht
  change t ∈ [rules[16].conclusions[0].args[6]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem I_FinishMutualAuth_Request {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[17] σ) (pre : values ex σ (input rules[17])) : values ex σ (output rules[17]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := fun p => pre rules[17].premises[2].args[0] (by decide +kernel) (true :: p)
  intro t ht
  change t ∈ [rules[17].conclusions[0].args[6], rules[17].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (pairPublic (zeroPublic) (firstMarked (zeroPublic))))

private theorem R_FinishMutualAuth_Response {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[18] σ) (pre : values ex σ (input rules[18])) : values ex σ (output rules[18]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := fun p => pre rules[18].premises[2].args[0] (by decide +kernel) (true :: false :: p)
  intro t ht
  change t ∈ [rules[18].conclusions[0].args[6], rules[18].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (firstMarked (zeroPublic)))

private theorem I_FinishMutualAuth_ProcessAndVerify {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[19] σ) (pre : values ex σ (input rules[19])) : values ex σ (output rules[19]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := fun p => pre rules[19].premises[2].args[0] (by decide +kernel) (true :: false :: p)
  intro t ht
  change t ∈ [rules[19].conclusions[0].args[6]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem Send_Message {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[20] σ) (_pre : values ex σ (input rules[20])) : values ex σ (output rules[20]) := by
  have h0 : Public (view ex (cls (σ ⟨"payload",.fresh⟩))) := by
    apply freshPublic fire ⟨"payload",.fresh⟩ rfl
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"payload",.fresh⟩) (.var ⟨"newPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "StartKeyExchange" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"payload",.fresh⟩) (.var ⟨"respPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "SendKEResponse" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[20].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem I_KeyUpdateVerify_RequestInitKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[22] σ) (pre : values ex σ (input rules[22])) : values ex σ (output rules[22]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[22].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[22].conclusions[0].args[6], rules[22].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (namePublic))

private theorem R_KeyUpdateVerify_ResponseInitKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[23] σ) (pre : values ex σ (input rules[23])) : values ex σ (output rules[23]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[23].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[23].conclusions[0].args[6]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem I_KeyUpdateVerify_RequestAllKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[24] σ) (pre : values ex σ (input rules[24])) : values ex σ (output rules[24]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[24].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[24].conclusions[0].args[6], rules[24].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (namePublic))

private theorem R_KeyUpdateVerify_ResponseAllKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[25] σ) (pre : values ex σ (input rules[25])) : values ex σ (output rules[25]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[25].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[25].conclusions[0].args[6]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem R_KeyUpdateEncap_ResponseRespKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[26] σ) (pre : values ex σ (input rules[26])) : values ex σ (output rules[26]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[26].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[26].conclusions[0].args[6], rules[26].conclusions[1].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact pairPublic (namePublic) (pairPublic (h0) (namePublic))

private theorem I_KeyUpdateEncapAck_RequestRespKey {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[27] σ) (pre : values ex σ (input rules[27])) : values ex σ (output rules[27]) := by
  have h0 : Public (view ex (cls (σ ⟨"version",.msg⟩))) := pre rules[27].premises[0].args[6] (by decide +kernel)
  intro t ht
  change t ∈ [rules[27].conclusions[0].args[6]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem I_SessionEnd_Request {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[28] σ) (_pre : values ex σ (input rules[28])) : values ex σ (output rules[28]) := by
  intro t ht
  change t ∈ [rules[28].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact namePublic

private theorem R_SessionEndAck_Response {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[29] σ) (_pre : values ex σ (input rules[29])) : values ex σ (output rules[29]) := by
  intro t ht
  change t ∈ [rules[29].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact namePublic

private theorem compromise {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[31] σ) (_pre : values ex σ (input rules[31])) : values ex σ (output rules[31]) := by
  intro t ht
  change t ∈ [rules[31].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  classical
  have leak : compromised ex = true := decide_eq_true (show ∃ i σ, Execution.Fired T ex i R[31] σ from ⟨i,σ,_fire⟩)
  change Public (DHObservation.pair (if ((if compromised ex then zero else publicName) []).2 2 then
    combine (view ex (cls (v σ "own_master_secret"))) zero else zero)
    (if ((if compromised ex then zero else publicName) []).2 2 then
    combine (view ex (cls (v σ "partner_master_secret"))) zero else zero))
  rw [leak]
  exact pairPublic zeroPublic zeroPublic

private theorem outbound {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[32] σ) (pre : values ex σ (input rules[32])) : values ex σ (output rules[32]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[32].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[32].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem inbound {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[33] σ) (pre : values ex σ (input rules[33])) : values ex σ (output rules[33]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[33].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[33].conclusions[0].args[0], rules[33].actions[0].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact h0

private theorem freshKnowledge {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[34] σ) (_pre : values ex σ (input rules[34])) : values ex σ (output rules[34]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.fresh⟩))) := by
    apply freshPublic fire ⟨"x",.fresh⟩ rfl
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"x",.fresh⟩) (.var ⟨"newPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "StartKeyExchange" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateByAction made valid (by decide +kernel) (.var ⟨"x",.fresh⟩) (.var ⟨"respPrivKey",.fresh⟩) (by decide +kernel) (by decide +kernel) "SendKEResponse" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[34].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem publicKnowledge {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[35] σ) (_pre : values ex σ (input rules[35])) : values ex σ (output rules[35]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.pub⟩))) := publicVar fire "x"
  intro t ht
  change t ∈ [rules[35].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem deduction {ex : Exe} (f : Tamarin.Semantics.FunSym) (σ : GSubst FV PV)
    (pre : values ex σ (input (appKRule f))) : values ex σ (output (appKRule f)) := by
  let ts : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  intro t ht
  change t ∈ [.app f.name ts] at ht
  obtain rfl := List.mem_singleton.mp ht
  rw [Term.inst_app]
  change Public (op f.name ((algebra (compromised ex) (selected ex)).evalList (ts.map (Term.inst σ))))
  rw [EquationModel.evalList_eq_map]
  apply publicOp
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
  apply ColumnInvariant.outputHolds
  by_cases empty : output r = []
  · intro t h; change t ∈ output r at h; rw [empty] at h; contradiction
  have active : r ∈ rules.filter (fun r => !(output r).isEmpty) := List.mem_filter.mpr ⟨member,by simpa using empty⟩
  change r ∈ [rules[0],rules[1],rules[3],rules[4],rules[5],rules[6],rules[7],rules[8],rules[9],rules[10],rules[11],rules[12],rules[13],rules[14],rules[15],rules[16],rules[17],rules[18],rules[19],rules[20],rules[22],rules[23],rules[24],rules[25],rules[26],rules[27],rules[28],rules[29],rules[31],rules[32],rules[33],rules[34],rules[35]] ++ ((T.sig.funs.filter (fun f => !f.priv && !T.sig.destructors.contains f.name)).map appKRule ++ [unionKRule]) at active
  rcases List.mem_append.mp active with active | app
  case inr =>
    rcases List.mem_append.mp app with app | unionRule
    case inr =>
      obtain rfl := List.mem_singleton.mp unionRule
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact bagLeft (ColumnInvariant.inputValues pre _ (List.mem_singleton_self _))
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact deduction f σ (ColumnInvariant.inputValues pre)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact CreateRootCert valid fire (ColumnInvariant.inputValues pre)
  · exact createDevice valid fire (ColumnInvariant.inputValues pre)
  · exact sharePK valid fire (ColumnInvariant.inputValues pre)
  · exact A_getCertHonest valid fire (ColumnInvariant.inputValues pre)
  · exact I_Version_FirstRequest valid fire (ColumnInvariant.inputValues pre)
  · exact R_Version_FirstResponse valid fire (ColumnInvariant.inputValues pre)
  · exact I_Capabilities_Request valid fire (ColumnInvariant.inputValues pre)
  · exact R_Capabilities_Response valid fire (ColumnInvariant.inputValues pre)
  · exact I_Algorithms_Request valid fire (ColumnInvariant.inputValues pre)
  · exact R_Algorithms_Response valid fire (ColumnInvariant.inputValues pre)
  · exact I_Algorithms_ProcessResponse valid fire (ColumnInvariant.inputValues pre)
  · exact I_Spawn_new_PK_Session valid fire (ColumnInvariant.inputValues pre)
  · exact R_Spawn_new_PK_Session valid fire (ColumnInvariant.inputValues pre)
  · exact I_KE_Request valid fire (ColumnInvariant.inputValues pre)
  · exact R_KE_Response valid fire (ColumnInvariant.inputValues pre)
  · exact I_KE_ProcessAndVerify valid fire (ColumnInvariant.inputValues pre)
  · exact I_FinishMutualAuth_Request valid fire (ColumnInvariant.inputValues pre)
  · exact R_FinishMutualAuth_Response valid fire (ColumnInvariant.inputValues pre)
  · exact I_FinishMutualAuth_ProcessAndVerify valid fire (ColumnInvariant.inputValues pre)
  · exact Send_Message valid fire (ColumnInvariant.inputValues pre)
  · exact I_KeyUpdateVerify_RequestInitKey valid fire (ColumnInvariant.inputValues pre)
  · exact R_KeyUpdateVerify_ResponseInitKey valid fire (ColumnInvariant.inputValues pre)
  · exact I_KeyUpdateVerify_RequestAllKey valid fire (ColumnInvariant.inputValues pre)
  · exact R_KeyUpdateVerify_ResponseAllKey valid fire (ColumnInvariant.inputValues pre)
  · exact R_KeyUpdateEncap_ResponseRespKey valid fire (ColumnInvariant.inputValues pre)
  · exact I_KeyUpdateEncapAck_RequestRespKey valid fire (ColumnInvariant.inputValues pre)
  · exact I_SessionEnd_Request valid fire (ColumnInvariant.inputValues pre)
  · exact R_SessionEndAck_Response valid fire (ColumnInvariant.inputValues pre)
  · exact compromise valid fire (ColumnInvariant.inputValues pre)
  · exact outbound valid fire (ColumnInvariant.inputValues pre)
  · exact inbound valid fire (ColumnInvariant.inputValues pre)
  · exact freshKnowledge valid fire (ColumnInvariant.inputValues pre)
  · exact publicKnowledge valid fire (ColumnInvariant.inputValues pre)

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    safe ex (p.inst E σ) := fire.premise_invariant valid (safe ex) (preserves valid) p mem

theorem network {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {x : Q} {t}
    (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Public (view ex x) :=
  Execution.valid_action_invariant valid (safe ex) (preserves valid) seen x (List.mem_singleton_self _)

end spdm_pk_auth.HandshakeNetwork
