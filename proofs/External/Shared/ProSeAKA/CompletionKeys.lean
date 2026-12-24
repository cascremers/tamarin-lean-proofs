import External.Shared.ProSeAKA.PeerAgreement
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayResponseUniqueness
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayResponseUniqueness

namespace CorpusLarge.Prose.PeerAgreement
open Tamarin.Semantics Derivation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

inductive TrafficField | session | encryption | integrity

def TrafficField.field : TrafficField → Field | .session => .session | .encryption => .encryption | .integrity => .integrity
def TrafficField.variableName : TrafficField → String
  | .session => "K_relay_sess" | .encryption => "K_relay_enc" | .integrity => "K_relay_int"
def protect : TrafficField → M → M
  | .session,s => s
  | .encryption,s => deriveKey s (pair (lit "0x00") (lit "confidential_algorithm"))
  | .integrity,s => deriveKey s (pair (lit "0x01") (lit "integrity_algorithm"))
def selectedNonce : Side → M → M → M | .remote,x,_ => x | .relay,_,y => y
def nonceName : Side → String | .remote => "Nonce1" | .relay => "Nonce2"

private theorem extract {m : Variant} (k : TrafficField) {a b : M} (eq : m.cls (protect k a) = m.cls (protect k b)) : m.cls a = m.cls b := by
  cases k
  · exact eq
  · exact (binaryFields m (name := "KDF") (by decide) eq).1
  · exact (binaryFields m (name := "KDF") (by decide) eq).1

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
private theorem keyMaterial (d : Side) (k : TrafficField) {i σ} (finish : Execution.Fired m.theory ex i (finishRule m d) σ) :
    ∃ base n₁ n₂, m.cls (protect k (deriveKey base (pair n₁ n₂))) = m.cls (v σ k.variableName) ∧
      m.cls (selectedNonce d n₁ n₂) = m.cls (fr σ (nonceName d)) := by
  cases m <;> cases d
  · let r := Variant.cp.theory.rules[36]
    let s := Variant.cp.theory.rules[34]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.cp.equations => f.args) same
    refine ⟨s.conclusions[0].args[18].inst τ,fr τ "Nonce1",fr τ "Nonce2",?_,Option.some.inj (col args 8)⟩
    cases k
    · exact Option.some.inj (col args 19)
    · exact Option.some.inj (col args 20)
    · exact Option.some.inj (col args 21)
  · let r := Variant.cp.theory.rules[35]
    let s := Variant.cp.theory.rules[32]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.cp.equations => f.args) same
    refine ⟨s.conclusions[0].args[13].inst τ,v τ "Nonce1",fr τ "Nonce2",?_,Option.some.inj (col args 15)⟩
    cases k
    · exact Option.some.inj (col args 16)
    · exact Option.some.inj (col args 17)
    · exact Option.some.inj (col args 18)
  · let r := Variant.up.theory.rules[26]
    let s := Variant.up.theory.rules[24]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.up.equations => f.args) same
    refine ⟨s.conclusions[0].args[18].inst τ,v τ "Nonce1",fr τ "Nonce2",?_,Option.some.inj (col args 8)⟩
    cases k
    · exact Option.some.inj (col args 20)
    · exact Option.some.inj (col args 21)
    · exact Option.some.inj (col args 22)
  · let r := Variant.up.theory.rules[25]
    let s := Variant.up.theory.rules[23]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.up.equations => f.args) same
    refine ⟨s.conclusions[0].args[14].inst τ,v τ "Nonce1",fr τ "Nonce2",?_,Option.some.inj (col args 16)⟩
    cases k
    · exact Option.some.inj (col args 17)
    · exact Option.some.inj (col args 18)
    · exact Option.some.inj (col args 19)

include valid in
private theorem upperHalf {i σ} (finish : Execution.Fired m.theory ex i (finishRule m .remote) σ) :
    ∃ lo hi, m.cls (pair lo hi) = m.cls (v σ "KsessID") ∧ m.cls hi = m.cls (fr σ "MSB_KsessID") := by
  cases m
  · let r := Variant.cp.theory.rules[36]
    let s := Variant.cp.theory.rules[34]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.cp.equations => f.args) same
    exact ⟨fr τ "LSB_KsessID",fr τ "MSB_KsessID",Option.some.inj (col args 22),Option.some.inj (col args 14)⟩
  · let r := Variant.up.theory.rules[26]
    let s := Variant.up.theory.rules[24]
    obtain ⟨ep,he,τ,_,_,_,same⟩ := finish.origin valid r.premises[0] (List.getElem_mem ..)
    change ep ∈ [(s,s.conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV Variant.up.equations => f.args) same
    exact ⟨fr τ "LSB_KsessID",fr τ "MSB_KsessID",Option.some.inj (col args 23),Option.some.inj (col args 14)⟩

include valid in
theorem uniqueId (d : Side) {i j σ τ} (one : Execution.Fired m.theory ex i (finishRule m d) σ)
    (two : Execution.Fired m.theory ex j (finishRule m d) τ) (same : m.cls (v σ "KsessID") = m.cls (v τ "KsessID")) : i = j := by
  cases d with
  | remote =>
    obtain ⟨_,_,a,hi⟩ := upperHalf valid one
    obtain ⟨_,_,b,hj⟩ := upperHalf valid two
    have eq := hi.symm.trans ((AgreementEvents.parts m (a.trans (same.trans b.symm))).2.trans hj)
    cases m
    · exact CP_5G_Prose_authentication_protocol.LinearSessions.upper valid one two eq
    · exact UP_5G_Prose_authentication_protocol.LinearSessions.upper valid one two eq
  | relay =>
    cases m
    · exact CP_5G_Prose_authentication_protocol.RelayCompletion.uniqueSession valid one two same
    · exact UP_5G_Prose_authentication_protocol.RelayCompletion.uniqueSession valid one two same

include valid in
theorem uniqueTraffic (d : Side) (k : TrafficField) (clean : NoChannelLeak m ex) {i j σ τ}
    (one : Execution.Fired m.theory ex i (finishRule m d) σ) (two : Execution.Fired m.theory ex j (finishRule m d) τ)
    (same : m.cls (v σ k.variableName) = m.cls (v τ k.variableName)) : i = j := by
  obtain ⟨u,n₁,n₂,a,mi⟩ := keyMaterial valid d k one
  obtain ⟨v,p₁,p₂,b,mj⟩ := keyMaterial valid d k two
  have session := extract k (a.trans (same.trans b.symm))
  have fields := AgreementEvents.parts m (binaryFields m (name := "KDF") (by decide) session).2
  have nonce : m.cls (selectedNonce d n₁ n₂) = m.cls (selectedNonce d p₁ p₂) := by cases d <;> first | exact fields.1 | exact fields.2
  have eq := mi.symm.trans (nonce.trans mj)
  cases m <;> cases d
  · exact CP_5G_Prose_authentication_protocol.LinearSessions.nonce valid one two eq
  · exact CP_5G_Prose_authentication_protocol.RelayResponseUniqueness.nonce valid clean one two eq
  · exact UP_5G_Prose_authentication_protocol.LinearSessions.nonce valid one two eq
  · exact UP_5G_Prose_authentication_protocol.RelayResponseUniqueness.nonce valid clean one two eq

end CorpusLarge.Prose.PeerAgreement
