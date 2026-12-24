import External.Shared.ProSeAKA.CompletionSignals
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelaySession

namespace UP_5G_Prose_authentication_protocol.AccessSuccess
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)


include valid in
private theorem relayTransaction {i0 σ0} (f0 : Execution.Fired T ex i0 R[25] σ0) :
    ∃ j τ, Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (fr σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "transactionid") = m.cls (fr σ0 "transactionid") := Option.some.inj (col args1 0)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[23].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (fr σ2 "transactionid") = m.cls (fr σ1 "transactionid") := Option.some.inj (col args2 0)
  exact ⟨i2,σ2,f2,(id2.trans id1)⟩

include valid clean in
private theorem servingTransaction {i0 σ0} (f0 : Execution.Fired T ex i0 R[27] σ0) :
    ∃ j τ, Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (v σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (v σ1 "transactionid") = m.cls (v σ0 "transactionid") := Option.some.inj (col args1 0)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (v σ2 "transactionid") = m.cls (v σ1 "transactionid") := Option.some.inj (col args2 0)
  obtain ⟨ep,he,σ3,i3,_,f3,args3⟩ := Path.sessionTransmission valid clean f2 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ2) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id3 : m.cls (fr σ3 "transactionid") = m.cls (v σ2 "transactionid") := Option.some.inj (col args3 0)
  exact ⟨i3,σ3,f3,(id3.trans (id2.trans id1))⟩

include valid in
private theorem servingChannel {i0 σ0} (f0 : Execution.Fired T ex i0 R[27] σ0) :
    ∃ j τ, Execution.Fired T ex j R[20] τ ∧ m.cls (fr τ "cid") = m.cls (fr σ0 "cid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "cid") = m.cls (fr σ0 "cid") := Option.some.inj (col args1 9)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 9)
  exact ⟨i2,σ2,f2,(id2.trans id1)⟩

include valid clean in
private theorem homeChannel {i0 σ0} (f0 : Execution.Fired T ex i0 R[28] σ0) :
    ∃ j τ, Execution.Fired T ex j R[20] τ ∧ m.cls (fr τ "cid") = m.cls (fr σ0 "cid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "cid") = m.cls (fr σ0 "cid") := Option.some.inj (col args1 11)
  obtain ⟨ep,he,σ2,i2,_,f2,args2⟩ := Path.sessionTransmission valid clean f1 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ1) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id2 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 0)
  exact ⟨i2,σ2,f2,(id2.trans id1)⟩

include valid in
private theorem distinct {i j σ τ} (relay : Execution.Fired T ex i R[19] σ) (serving : Execution.Fired T ex j R[20] τ) :
    m.cls (fr σ "transactionid") ≠ m.cls (fr τ "cid") :=
  relay.separateByAction serving valid (by decide +kernel) (.var ⟨"transactionid",.fresh⟩) (.var ⟨"cid",.fresh⟩)
    (List.getElem_mem (n := 0) (by decide +kernel)) (List.getElem_mem (n := 1) (by decide +kernel))
    "Start_PKMF_Session" (by decide +kernel) (by decide +kernel)

include valid clean in
theorem serving {i σ} (recv : Execution.Fired T ex i R[27] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[25] τ ∧
      (R[25].conclusions[1].inst E τ).args = (R[27].premises[1].inst E σ).args := by
  obtain ⟨ep,he,τ,j,lt,sent,args⟩ := CompletionSignals.sender valid clean recv R[27].premises[1] (List.getElem_mem ..) rfl rfl
  change ep ∈ [(R[25],R[25].conclusions[1]),(R[27],R[27].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨j,τ,lt,sent,args⟩
  · obtain ⟨_,ρ,relay,tid⟩ := servingTransaction valid clean recv
    obtain ⟨_,π,serv,cid⟩ := servingChannel valid sent
    exact (distinct valid relay serv (tid.trans ((Option.some.inj (col args 0)).symm.trans cid.symm))).elim

include valid clean in
theorem home {i σ} (recv : Execution.Fired T ex i R[28] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[27] τ ∧
      (R[27].conclusions[0].inst E τ).args = (R[28].premises[1].inst E σ).args := by
  obtain ⟨ep,he,τ,j,lt,sent,args⟩ := CompletionSignals.sender valid clean recv R[28].premises[1] (List.getElem_mem ..) rfl rfl
  change ep ∈ [(R[25],R[25].conclusions[1]),(R[27],R[27].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_,ρ,relay,tid⟩ := relayTransaction valid sent
    obtain ⟨_,π,serv,cid⟩ := homeChannel valid clean recv
    exact (distinct valid relay serv (tid.trans ((Option.some.inj (col args 0)).trans cid.symm))).elim
  · exact ⟨j,τ,lt,sent,args⟩

end UP_5G_Prose_authentication_protocol.AccessSuccess
