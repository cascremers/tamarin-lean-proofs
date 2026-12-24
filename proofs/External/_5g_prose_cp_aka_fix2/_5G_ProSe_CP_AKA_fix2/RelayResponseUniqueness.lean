import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.LinearSessions
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelaySession

namespace CP_5G_Prose_authentication_protocol.RelayResponseUniqueness
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)

include valid clean in
/-- The allocated home-network nonce and serving-network channel identify the relay transaction. -/
private theorem orders {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) :
    ∃ h ρ j τ, Execution.Fired T ex h R[30] ρ ∧ Execution.Fired T ex j R[20] τ ∧
      m.cls (fr ρ "Nonce2") = m.cls (fr σ0 "Nonce2") ∧ m.cls (fr ρ "cid") = m.cls (fr τ "cid") ∧
      m.cls (v τ "transactionid") = m.cls (fr σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨i2,σ2,_,f2,_,packet⟩ := RelaySession.serving valid clean f1
  obtain ⟨ep,he,ρ,h,_,issued,reply⟩ := Path.sessionTransmission valid clean f2 R[31].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateResponse2" (RelaySession.content R[31].premises[1] σ2) rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have n0 : m.cls (fr σ1 "Nonce2") = m.cls (fr σ0 "Nonce2") := Option.some.inj (col a1 15)
  have n1 : m.cls (fr σ2 "Nonce2") = m.cls (fr σ1 "Nonce2") := (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col packet 3))).2).2).2
  have n2 : m.cls (fr ρ "Nonce2") = m.cls (fr σ2 "Nonce2") := (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col reply 3))).2).2).2
  have t0 : m.cls (fr σ1 "transactionid") = m.cls (fr σ0 "transactionid") := Option.some.inj (col a1 0)
  have t1 : m.cls (v σ2 "transactionid") = m.cls (fr σ1 "transactionid") := Option.some.inj (col packet 0)
  have cid : m.cls (fr ρ "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col reply 0)
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  obtain ⟨ep,he,σ4,i4,lt4,f4,eq4⟩ := f3.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a4 := congrArg (fun f : GFact FV PV E => f.args) eq4
  obtain ⟨ep,he,σ5,i5,lt5,f5,eq5⟩ := f4.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a5 := congrArg (fun f : GFact FV PV E => f.args) eq5
  have c3 : m.cls (fr σ3 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col a3 7)
  have t3 : m.cls (v σ3 "transactionid") = m.cls (v σ2 "transactionid") := Option.some.inj (col a3 0)
  have c4 : m.cls (fr σ4 "cid") = m.cls (fr σ3 "cid") := Option.some.inj (col a4 7)
  have t4 : m.cls (v σ4 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col a4 0)
  have c5 : m.cls (fr σ5 "cid") = m.cls (fr σ4 "cid") := Option.some.inj (col a5 7)
  have t5 : m.cls (v σ5 "transactionid") = m.cls (v σ4 "transactionid") := Option.some.inj (col a5 0)
  exact ⟨h,ρ,i5,σ5,issued,f5,n2.trans (n1.trans n0),
    cid.trans (c3.symm.trans (c4.symm.trans (c5.symm))),
    t5.trans (t4.trans (t3.trans (t1.trans (t0))))⟩

include valid clean in
theorem nonce {i j σ τ} (one : Execution.Fired T ex i R[35] σ) (two : Execution.Fired T ex j R[35] τ)
    (eq : m.cls (fr σ "Nonce2") = m.cls (fr τ "Nonce2")) : i = j := by
  obtain ⟨_,ρ₁,_,π₁,h₁,s₁,n₁,c₁,t₁⟩ := orders valid clean one
  obtain ⟨_,ρ₂,_,π₂,h₂,s₂,n₂,c₂,t₂⟩ := orders valid clean two
  have homes := h₁.sameAllocation h₂ valid (by decide +kernel) (n₁.trans (eq.trans n₂.symm))
    (List.getElem_mem (n := 2) (by change 2 < 3; decide)) (List.getElem_mem (n := 2) (by change 2 < 3; decide))
  have channel := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[1]?.bind (fun f => f.args[0]?)) homes
  change some (m.cls (fr ρ₁ "cid")) = some (m.cls (fr ρ₂ "cid")) at channel
  have serving := s₁.sameAllocation s₂ valid (by decide +kernel) (c₁.symm.trans ((Option.some.inj channel).trans c₂))
    (List.getElem_mem (n := 1) (by change 1 < 4; decide)) (List.getElem_mem (n := 1) (by change 1 < 4; decide))
  have transaction := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind (fun f => f.args[0]?)) serving
  change some (m.cls (v π₁ "transactionid")) = some (m.cls (v π₂ "transactionid")) at transaction
  exact LinearSessions.transaction valid one two (t₁.symm.trans ((Option.some.inj transaction).trans t₂))

end CP_5G_Prose_authentication_protocol.RelayResponseUniqueness
