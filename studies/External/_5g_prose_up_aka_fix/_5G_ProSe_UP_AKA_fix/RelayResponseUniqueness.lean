import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.LinearSessions
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelaySession

namespace UP_5G_Prose_authentication_protocol.RelayResponseUniqueness
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)

include valid clean in
/-- The allocated home-network nonce and serving-network channel identify the relay transaction. -/
private theorem orders {i0 σ0} (f0 : Execution.Fired T ex i0 R[25] σ0) :
    ∃ h ρ j τ, Execution.Fired T ex h R[21] ρ ∧ Execution.Fired T ex j R[20] τ ∧
      m.cls (fr ρ "Nonce2") = m.cls (fr σ0 "Nonce2") ∧ m.cls (fr ρ "cid") = m.cls (fr τ "cid") ∧
      m.cls (v τ "transactionid") = m.cls (fr σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨i2,σ2,_,f2,_,packet⟩ := RelaySession.serving valid clean f1
  obtain ⟨ep,he,ρ,h,_,issued,reply⟩ := Path.sessionTransmission valid clean f2 R[22].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse" (RelaySession.content R[22].premises[1] σ2) rfl
  change ep ∈ [(R[21],R[21].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have n0 : m.cls (fr σ1 "Nonce2") = m.cls (fr σ0 "Nonce2") := Option.some.inj (col a1 16)
  have n1 : m.cls (fr σ2 "Nonce2") = m.cls (fr σ1 "Nonce2") := (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col packet 3))).2).2).1
  have n2 : m.cls (fr ρ "Nonce2") = m.cls (fr σ2 "Nonce2") := (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col reply 3))).2).2).1
  have t0 : m.cls (fr σ1 "transactionid") = m.cls (fr σ0 "transactionid") := Option.some.inj (col a1 0)
  have t1 : m.cls (v σ2 "transactionid") = m.cls (fr σ1 "transactionid") := Option.some.inj (col packet 0)
  have cid : m.cls (fr ρ "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col reply 0)
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have c3 : m.cls (fr σ3 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col a3 9)
  have t3 : m.cls (v σ3 "transactionid") = m.cls (v σ2 "transactionid") := Option.some.inj (col a3 0)
  exact ⟨h,ρ,i3,σ3,issued,f3,n2.trans (n1.trans n0),
    cid.trans (c3.symm),
    t3.trans (t1.trans (t0))⟩

include valid clean in
theorem nonce {i j σ τ} (one : Execution.Fired T ex i R[25] σ) (two : Execution.Fired T ex j R[25] τ)
    (eq : m.cls (fr σ "Nonce2") = m.cls (fr τ "Nonce2")) : i = j := by
  obtain ⟨_,ρ₁,_,π₁,h₁,s₁,n₁,c₁,t₁⟩ := orders valid clean one
  obtain ⟨_,ρ₂,_,π₂,h₂,s₂,n₂,c₂,t₂⟩ := orders valid clean two
  have homes := h₁.sameAllocation h₂ valid (by decide +kernel) (n₁.trans (eq.trans n₂.symm))
    (List.getElem_mem (n := 7) (by change 7 < 9; decide)) (List.getElem_mem (n := 7) (by change 7 < 9; decide))
  have channel := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[2]?.bind (fun f => f.args[0]?)) homes
  change some (m.cls (fr ρ₁ "cid")) = some (m.cls (fr ρ₂ "cid")) at channel
  have serving := s₁.sameAllocation s₂ valid (by decide +kernel) (c₁.symm.trans ((Option.some.inj channel).trans c₂))
    (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have transaction := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun f => f.args[0]?)) serving
  change some (m.cls (v π₁ "transactionid")) = some (m.cls (v π₂ "transactionid")) at transaction
  exact LinearSessions.transaction valid one two (t₁.symm.trans ((Option.some.inj transaction).trans t₂))

end UP_5G_Prose_authentication_protocol.RelayResponseUniqueness
