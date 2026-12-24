import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ExchangeSecret
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskFinish

namespace composition_spdm_fix.FinishedKeys
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev kdf (mode a b : Message) (label : String) : Message := .app "hkdf" [mode,a,b,lit label]
abbrev finished (mode a b ver : Message) (label : String) := kdf mode (kdf mode a b label) ver "finished"

theorem kdfParts {m n a b c d : Message} {s t : String} (h : cls (kdf m a b s) = cls (kdf n c d t)) :
    cls m = cls n ∧ cls a = cls c ∧ s = t := by
  have eq := List.cons.inj (ConstructorOccurrence.application_fields "hkdf" [m,a,b,lit s] [n,c,d,lit t]
    (PskFinish.sound _ (by simp) _) h)
  have tail := List.cons.inj eq.2
  have last := (List.cons.inj (List.cons.inj tail.2).2).1
  exact ⟨eq.1,tail.1,String.toByteArray_inj.mp (Term.pub.inj
    (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) (a := lit s) (b := lit t) rfl rfl last))⟩

abbrev Data (secret init resp : Q) :=
  ∃ mode ss th ver : Message, cls ss = secret ∧ cls (finished mode ss th ver "init_hs_data") = init ∧
    cls (finished mode ss th ver "resp_hs_data") = resp

theorem secretsAgree {s t a b c d : Q} (first : Data s a b) (second : Data t c d)
    (same : a = c ∨ b = d) : s = t := by
  obtain ⟨_,x,_,_,sx,ax,bx⟩ := first
  obtain ⟨_,y,_,_,sy,ay,by'⟩ := second
  rcases same with hi | hr
  · exact (sx.symm.trans (kdfParts (kdfParts ((ax.trans hi).trans ay.symm)).2.1).2.1).trans sy
  · exact (sx.symm.trans (kdfParts (kdfParts ((bx.trans hr).trans by'.symm)).2.1).2.1).trans sy

theorem directionsDiffer {s t a b c d : Q} (first : Data s a b) (second : Data t c d) : a ≠ d := by
  intro same
  obtain ⟨_,_,_,_,_,ax,_⟩ := first
  obtain ⟨_,_,_,_,_,_,dy⟩ := second
  exact (by decide : "init_hs_data" ≠ "resp_hs_data") (kdfParts (kdfParts ((ax.trans same).trans dy.symm)).2.1).2.2

abbrev Hidden (ex : Exe) (q : Q) :=
  PskFinish.protectedValue ex q = true ∨ DHObservation.marked (view (selected ex) q) = true

theorem hidden {ex : Exe} {s a b : Q} (data : Data s a b) (secret : Hidden ex s) :
    Hidden ex a ∧ Hidden ex b := by
  obtain ⟨mode,ss,th,ver,rfl,rfl,rfl⟩ := data
  rcases secret with psk | dh
  · exact ⟨Or.inl psk,Or.inl psk⟩
  · exact ⟨Or.inr dh,Or.inr dh⟩

abbrev keys (σ : GSubst FV PV) := Data (cls (v σ "handshake_secret"))
  (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key"))
abbrev column {a b : GFact FV PV E} (eq : a = b) (i : Nat) := congrArg (fun f => f.args[i]?) eq

private theorem carry {s a b s' a' b' : Q} (data : Data s a b) (hs : some s = some s')
    (hi : some a = some a') (hr : some b = some b') : Data s' a' b' :=
  Option.some.inj hs ▸ Option.some.inj hi ▸ Option.some.inj hr ▸ data

private theorem base33 (σ : GSubst FV PV) : Data (cls (R[33].conclusions[0].args[12].inst σ))
    (cls (R[33].conclusions[0].args[13].inst σ)) (cls (R[33].conclusions[0].args[14].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[33].conclusions[0].args[13] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

private theorem base50 (σ : GSubst FV PV) : Data (cls (R[50].conclusions[0].args[12].inst σ))
    (cls (R[50].conclusions[0].args[13].inst σ)) (cls (R[50].conclusions[0].args[14].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[50].conclusions[0].args[13] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

private theorem base56 (σ : GSubst FV PV) : Data (cls (R[56].conclusions[0].args[12].inst σ))
    (cls (R[56].conclusions[0].args[13].inst σ)) (cls (R[56].conclusions[0].args[14].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[56].conclusions[0].args[13] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

private theorem base32 (σ : GSubst FV PV) : Data (cls (R[32].conclusions[0].args[10].inst σ))
    (cls (R[32].conclusions[0].args[12].inst σ)) (cls (R[32].conclusions[0].args[11].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[32].conclusions[0].args[12] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

private theorem base49 (σ : GSubst FV PV) : Data (cls (R[49].conclusions[0].args[10].inst σ))
    (cls (R[49].conclusions[0].args[12].inst σ)) (cls (R[49].conclusions[0].args[11].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[49].conclusions[0].args[12] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

private theorem base55 (σ : GSubst FV PV) : Data (cls (R[55].conclusions[0].args[10].inst σ))
    (cls (R[55].conclusions[0].args[12].inst σ)) (cls (R[55].conclusions[0].args[11].inst σ)) :=
  ⟨_,_,(Signatures.argument (Signatures.argument R[55].conclusions[0].args[12] 1) 2).inst σ,v σ "version",rfl,rfl,rfl⟩

theorem data34 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[34] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[34].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base33 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base50 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base56 τ) (column eq 12) (column eq 13) (column eq 14)

theorem data38 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[38] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[38].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base33 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base50 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base56 τ) (column eq 12) (column eq 13) (column eq 14)

theorem data40 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[40] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[40].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base33 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base50 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base56 τ) (column eq 12) (column eq 13) (column eq 14)

theorem data57 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[57] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[57].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base33 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base50 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base56 τ) (column eq 12) (column eq 13) (column eq 14)

theorem data51 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[51] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[51].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base33 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base50 τ) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (base56 τ) (column eq 12) (column eq 13) (column eq 14)

theorem data36 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[36] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[36].premises[0] (List.getElem_mem ..) 16 "SENT_DIGEST" rfl
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · exact carry (data34 valid prior) (column eq 12) (column eq 13) (column eq 14)

theorem data43 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[43] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[43].premises[0] (List.getElem_mem ..) 16 "READY_MUTAUTH" rfl
  change ep ∈ [(R[36],R[36].conclusions[0]),(R[38],R[38].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact carry (data36 valid prior) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (data38 valid prior) (column eq 12) (column eq 13) (column eq 14)

theorem data42 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[42] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[42].premises[0] (List.getElem_mem ..) 16 "PROCESS_FINISH_REQUEST" rfl
  change ep ∈ [(R[40],R[40].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · exact carry (data40 valid prior) (column eq 12) (column eq 13) (column eq 14)

theorem data45 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[45] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[45].premises[0] (List.getElem_mem ..) 16 "PROCESS_FINISH_REQUEST_AUTH" rfl
  change ep ∈ [(R[43],R[43].conclusions[0]),(R[57],R[57].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact carry (data43 valid prior) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (data57 valid prior) (column eq 12) (column eq 13) (column eq 14)

theorem data59 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[59] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[59].premises[0] (List.getElem_mem ..) 16 "PROCESS_FINISH_REQUEST_AUTH" rfl
  change ep ∈ [(R[43],R[43].conclusions[0]),(R[57],R[57].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact carry (data43 valid prior) (column eq 12) (column eq 13) (column eq 14)
  · exact carry (data57 valid prior) (column eq 12) (column eq 13) (column eq 14)

theorem data35 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[35] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[35].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base32 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base49 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base55 τ) (column eq 10) (column eq 12) (column eq 11)

theorem data39 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[39] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[39].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base32 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base49 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base55 τ) (column eq 10) (column eq 12) (column eq 11)

theorem data41 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[41] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[41].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base32 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base49 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base55 τ) (column eq 10) (column eq 12) (column eq 11)

theorem data52 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[52] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[52].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact carry (base32 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base49 τ) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (base55 τ) (column eq 10) (column eq 12) (column eq 11)

theorem data37 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[37] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[37].premises[0] (List.getElem_mem ..) 14 "ACK_DIGEST" rfl
  change ep ∈ [(R[35],R[35].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · exact carry (data35 valid prior) (column eq 10) (column eq 12) (column eq 11)

theorem data44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[44] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[44].premises[0] (List.getElem_mem ..) 14 "READY_MUTAUTH" rfl
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[39],R[39].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact carry (data37 valid prior) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (data39 valid prior) (column eq 10) (column eq 12) (column eq 11)

theorem data58 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[58] σ) : keys σ := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[58].premises[0] (List.getElem_mem ..) 14 "READY_MUTAUTH" rfl
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[39],R[39].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact carry (data37 valid prior) (column eq 10) (column eq 12) (column eq 11)
  · exact carry (data39 valid prior) (column eq 10) (column eq 12) (column eq 11)

end composition_spdm_fix.FinishedKeys
