import External.Shared.ProSeAKA.CompletionSignals
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelaySession

namespace CP_5G_Prose_authentication_protocol.AccessSuccess
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (clean : NoChannelLeak m ex)


include valid in
private theorem relayTransaction {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) :
    ∃ j τ, Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (fr σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "transactionid") = m.cls (fr σ0 "transactionid") := Option.some.inj (col args1 0)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[32].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (fr σ2 "transactionid") = m.cls (fr σ1 "transactionid") := Option.some.inj (col args2 0)
  obtain ⟨ep,he,σ3,i3,_,f3,fact3⟩ := f2.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have id3 : m.cls (fr σ3 "transactionid") = m.cls (fr σ2 "transactionid") := Option.some.inj (col args3 0)
  obtain ⟨ep,he,σ4,i4,_,f4,fact4⟩ := f3.origin valid R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  have id4 : m.cls (fr σ4 "transactionid") = m.cls (fr σ3 "transactionid") := Option.some.inj (col args4 0)
  exact ⟨i4,σ4,f4,(id4.trans (id3.trans (id2.trans id1)))⟩

include valid clean in
private theorem servingTransaction {i0 σ0} (f0 : Execution.Fired T ex i0 R[37] σ0) :
    ∃ j τ, Execution.Fired T ex j R[19] τ ∧ m.cls (fr τ "transactionid") = m.cls (v σ0 "transactionid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[37].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (v σ1 "transactionid") = m.cls (v σ0 "transactionid") := Option.some.inj (col args1 0)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (v σ2 "transactionid") = m.cls (v σ1 "transactionid") := Option.some.inj (col args2 0)
  obtain ⟨ep,he,σ3,i3,_,f3,fact3⟩ := f2.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have id3 : m.cls (v σ3 "transactionid") = m.cls (v σ2 "transactionid") := Option.some.inj (col args3 0)
  obtain ⟨ep,he,σ4,i4,_,f4,fact4⟩ := f3.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  have id4 : m.cls (v σ4 "transactionid") = m.cls (v σ3 "transactionid") := Option.some.inj (col args4 0)
  obtain ⟨ep,he,σ5,i5,_,f5,args5⟩ := Path.sessionTransmission valid clean f4 R[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (RelaySession.content R[20].premises[3] σ4) rfl
  change ep ∈ [(R[19],R[19].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id5 : m.cls (fr σ5 "transactionid") = m.cls (v σ4 "transactionid") := Option.some.inj (col args5 0)
  exact ⟨i5,σ5,f5,(id5.trans (id4.trans (id3.trans (id2.trans id1))))⟩

include valid in
private theorem servingChannel {i0 σ0} (f0 : Execution.Fired T ex i0 R[37] σ0) :
    ∃ j τ, Execution.Fired T ex j R[20] τ ∧ m.cls (fr τ "cid") = m.cls (fr σ0 "cid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[37].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "cid") = m.cls (fr σ0 "cid") := Option.some.inj (col args1 7)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 7)
  obtain ⟨ep,he,σ3,i3,_,f3,fact3⟩ := f2.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  have id3 : m.cls (fr σ3 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col args3 7)
  obtain ⟨ep,he,σ4,i4,_,f4,fact4⟩ := f3.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args4 := congrArg (fun f : GFact FV PV E => f.args) fact4
  have id4 : m.cls (fr σ4 "cid") = m.cls (fr σ3 "cid") := Option.some.inj (col args4 7)
  exact ⟨i4,σ4,f4,(id4.trans (id3.trans (id2.trans id1)))⟩

include valid clean in
private theorem homeChannel {i0 σ0} (f0 : Execution.Fired T ex i0 R[38] σ0) :
    ∃ j τ, Execution.Fired T ex j R[20] τ ∧ m.cls (fr τ "cid") = m.cls (fr σ0 "cid") := by
  obtain ⟨ep,he,σ1,i1,_,f1,fact1⟩ := f0.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args1 := congrArg (fun f : GFact FV PV E => f.args) fact1
  have id1 : m.cls (fr σ1 "cid") = m.cls (fr σ0 "cid") := Option.some.inj (col args1 10)
  obtain ⟨ep,he,σ2,i2,_,f2,fact2⟩ := f1.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  have id2 : m.cls (fr σ2 "cid") = m.cls (fr σ1 "cid") := Option.some.inj (col args2 10)
  obtain ⟨ep,he,σ3,i3,_,f3,args3⟩ := Path.sessionTransmission valid clean f2 R[21].premises[1] (List.getElem_mem ..) rfl
    "ProseAuthenticateRequest" (RelaySession.content R[21].premises[1] σ2) rfl
  change ep ∈ [(R[20],R[20].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have id3 : m.cls (fr σ3 "cid") = m.cls (fr σ2 "cid") := Option.some.inj (col args3 0)
  exact ⟨i3,σ3,f3,(id3.trans (id2.trans id1))⟩

include valid in
private theorem distinct {i j σ τ} (relay : Execution.Fired T ex i R[19] σ) (serving : Execution.Fired T ex j R[20] τ) :
    m.cls (fr σ "transactionid") ≠ m.cls (fr τ "cid") :=
  relay.separateByAction serving valid (by decide +kernel) (.var ⟨"transactionid",.fresh⟩) (.var ⟨"cid",.fresh⟩)
    (List.getElem_mem (n := 0) (by decide +kernel)) (List.getElem_mem (n := 1) (by decide +kernel))
    "Start_AMF_Session" (by decide +kernel) (by decide +kernel)

include valid clean in
theorem serving {i σ} (recv : Execution.Fired T ex i R[37] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[35] τ ∧
      (R[35].conclusions[1].inst E τ).args = (R[37].premises[1].inst E σ).args := by
  obtain ⟨ep,he,τ,j,lt,sent,args⟩ := CompletionSignals.sender valid clean recv R[37].premises[1] (List.getElem_mem ..) rfl rfl
  change ep ∈ [(R[35],R[35].conclusions[1]),(R[37],R[37].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨j,τ,lt,sent,args⟩
  · obtain ⟨_,ρ,relay,tid⟩ := servingTransaction valid clean recv
    obtain ⟨_,π,serv,cid⟩ := servingChannel valid sent
    exact (distinct valid relay serv (tid.trans ((Option.some.inj (col args 0)).symm.trans cid.symm))).elim

include valid clean in
theorem home {i σ} (recv : Execution.Fired T ex i R[38] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[37] τ ∧
      (R[37].conclusions[0].inst E τ).args = (R[38].premises[1].inst E σ).args := by
  obtain ⟨ep,he,τ,j,lt,sent,args⟩ := CompletionSignals.sender valid clean recv R[38].premises[1] (List.getElem_mem ..) rfl rfl
  change ep ∈ [(R[35],R[35].conclusions[1]),(R[37],R[37].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_,ρ,relay,tid⟩ := relayTransaction valid sent
    obtain ⟨_,π,serv,cid⟩ := homeChannel valid clean recv
    exact (distinct valid relay serv (tid.trans ((Option.some.inj (col args 0)).trans cid.symm))).elim
  · exact ⟨j,τ,lt,sent,args⟩

end CP_5G_Prose_authentication_protocol.AccessSuccess
