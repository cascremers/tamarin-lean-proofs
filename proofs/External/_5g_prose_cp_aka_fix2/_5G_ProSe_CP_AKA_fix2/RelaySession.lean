import External.Shared.ProSeAKA.TrafficPolicy

namespace CP_5G_Prose_authentication_protocol.RelaySession
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
abbrev content (p : Fact TheoryTerm) (σ : GSubst FV PV) :=
  ((TupleTags.rawField [.right] (p.args[3]?.getD (.pub ""))).getD (.pub "")).inst σ
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem relayRequest {i0 σ0} (f0 : Execution.Fired T ex i0 R[32] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (fr σ0 "transactionid") ∧
      m.cls (fr τ "idHN") = m.cls (v σ0 "idHN") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have transactionid1 : m.cls (fr σ1 "transactionid") = m.cls (fr σ0 "transactionid") := Option.some.inj (col a1 0)
  have idHN1 : m.cls (fr σ1 "idHN") = m.cls (v σ0 "idHN") := Option.some.inj (col a1 5)
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have transactionid2 : m.cls (fr σ2 "transactionid") = m.cls (fr σ1 "transactionid") := Option.some.inj (col a2 0)
  have idHN2 : m.cls (v σ2 "idHN") = m.cls (fr σ1 "idHN") := Option.some.inj (col a2 5)
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have transactionid3 : m.cls (fr σ3 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col a3 0)
  have idHN3 : m.cls (fr σ3 "idHN") = m.cls (v σ2 "idHN") := Option.some.inj (col a3 5)
  exact ⟨i3,σ3,by omega,f3,transactionid3.trans (transactionid2.trans (transactionid1)),idHN3.trans (idHN2.trans (idHN1))⟩

include valid in
private theorem servingRequest (clean : NoChannelLeak m ex) {i0 σ0} (f0 : Execution.Fired T ex i0 R[31] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (v σ0 "transactionid") ∧
      m.cls (fr τ "idHN") = m.cls (v σ0 "idHN") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have transactionid1 : m.cls (v σ1 "transactionid") = m.cls (v σ0 "transactionid") := Option.some.inj (col a1 0)
  have idHN1 : m.cls (v σ1 "idHN") = m.cls (v σ0 "idHN") := Option.some.inj (col a1 4)
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have transactionid2 : m.cls (v σ2 "transactionid") = m.cls (v σ1 "transactionid") := Option.some.inj (col a2 0)
  have idHN2 : m.cls (v σ2 "idHN") = m.cls (v σ1 "idHN") := Option.some.inj (col a2 4)
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have transactionid3 : m.cls (v σ3 "transactionid") = m.cls (v σ2 "transactionid") := Option.some.inj (col a3 0)
  have idHN3 : m.cls (fr σ3 "idHN") = m.cls (v σ2 "idHN") := Option.some.inj (col a3 4)
  obtain ⟨ep,he,σ4,i4,lt4,f4,a4⟩ := Path.sessionTransmission valid clean f3 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (content R[20].premises[3] σ3) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have transactionid4 : m.cls (fr σ4 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col a4 0)
  have idHN4 : m.cls (fr σ4 "idHN") = m.cls (fr σ3 "idHN") := (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (AgreementEvents.parts m (Option.some.inj (col a4 3))).2).2).1).2
  exact ⟨i4,σ4,by omega,f4,transactionid4.trans (transactionid3.trans (transactionid2.trans (transactionid1))),idHN4.trans (idHN3.trans (idHN2.trans (idHN1)))⟩

include valid in
theorem serving (clean : NoChannelLeak m ex) {i σ} (recv : Execution.Fired T ex i R[32] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[31] τ ∧ m.cls (v τ "idHN") = m.cls (v σ "idHN") ∧
      (R[31].conclusions[1].inst E τ).args = (R[32].premises[2].inst E σ).args := by
  obtain ⟨ep,he,τ,j,lt,send,args⟩ := Path.sessionTransmission valid clean recv R[32].premises[2] (List.getElem_mem ..) rfl
    "relaykeyresponse" (content R[32].premises[2] σ) rfl
  change ep ∈ [(R[31],R[31].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨_,ρ,_,localStart,localId,localHome⟩ := relayRequest valid recv
  obtain ⟨_,π,_,peerStart,peerId,peerHome⟩ := servingRequest valid clean send
  have txn : m.cls (fr π "transactionid") = m.cls (fr ρ "transactionid") :=
    peerId.trans ((Option.some.inj (col args 0)).trans localId.symm)
  have joined := peerStart.sameAllocation localStart valid (by decide +kernel) txn
    (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have same := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun (f : GFact FV PV E) => f.args[5]?) joined
  have home : m.cls (fr π "idHN") = m.cls (fr ρ "idHN") := Option.some.inj same
  exact ⟨j,τ,lt,send,peerHome.symm.trans (home.trans localHome),args⟩

end CP_5G_Prose_authentication_protocol.RelaySession
