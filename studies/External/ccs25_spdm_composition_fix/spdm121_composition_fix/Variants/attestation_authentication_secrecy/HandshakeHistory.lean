import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ExchangeSecret
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishSignatures
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskFinishKeys

namespace composition_spdm_fix.HandshakeHistory
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret TamarinDyLean.Transcript TupleTags
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}
abbrev request := "Get_Key_Exchange"
abbrev stateIn (r : Nat) := ((R[r]?.bind (·.premises[0]?)).bind (·.args[8]?)).getD (.pub "")
abbrev stateOut (r : Nat) := ((R[r]?.bind (·.conclusions[0]?)).bind (·.args[8]?)).getD (.pub "")
abbrev contains (v : Value T.sig) (q : Q) := (codec T.sig).pack request v ∈ flat Transcripts.laws q
abbrev sentBag (r : Nat) := Signatures.argument (Signatures.tail 2 (FinishSignatures.signedBody r)) 0
abbrev checkedBody (r e : Nat) := ((R[r]?.bind (·.actions[e]?)).bind (·.args[0]?)).getD (.pub "")
abbrev acceptedBag (r e : Nat) := Signatures.argument (Signatures.tail 2 (checkedBody r e)) 0

def initPacket (σ : GSubst FV PV) (sort : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[31].conclusions[1].args[0].inst σ,T.built_term Transcripts.laws.ok.natsyms sort _ (by decide +kernel)⟩
def respPacket (σ : GSubst FV PV) (sort : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[32].premises[5].args[0].inst σ,T.built_term Transcripts.laws.ok.natsyms sort _ (by decide +kernel)⟩

abbrev FromI (ex : Exe) (bag : Q) := ∃ τ j, ∃ sort : τ.RespectsSorts T.sig,
  (Execution.Fired T ex j R[31] τ ∨ Execution.Fired T ex j R[54] τ) ∧ contains (initPacket τ sort) bag
abbrev FromR (ex : Exe) (bag secret : Q) := PskFinish.protectedValue ex secret = true ∨
  ∃ τ j, ∃ sort : τ.RespectsSorts T.sig, (Execution.Fired T ex j R[32] τ ∨ Execution.Fired T ex j R[55] τ) ∧
    contains (respPacket τ sort) bag ∧ cls (R[32].conclusions[0].args[10].inst τ) = secret

private def keeps (a b : TheoryTerm) := decide ((Pattern.read a).source = a ∧ (Pattern.read b).source = b ∧
  (Pattern.read a).declared T.sig = true ∧ (Pattern.read b).declared T.sig = true ∧
  (Pattern.read a).residual = (Pattern.read b).residual ∧ request ∉ (Pattern.read a).fields.map Prod.fst)

theorem carry {a b : TheoryTerm} (check : keeps a b = true) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts T.sig) {v : Value T.sig} (h : contains v (cls (a.inst σ))) : contains v (cls (b.inst σ)) := by
  obtain ⟨asrc,bsrc,ad,bd,same,absent⟩ := of_decide_eq_true check
  exact Pattern.carry_field Transcripts.laws σ sorted asrc bsrc ad bd same request v absent h

private theorem carryI {a b : TheoryTerm} (check : keeps a b = true) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts T.sig) (h : FromI ex (cls (a.inst σ))) : FromI ex (cls (b.inst σ)) := by
  obtain ⟨τ,j,hτ,fire,packet⟩ := h
  exact ⟨τ,j,hτ,fire,carry check sorted packet⟩

private theorem carryR {a b : TheoryTerm} (check : keeps a b = true) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts T.sig) {k : Q} (h : FromR ex (cls (a.inst σ)) k) : FromR ex (cls (b.inst σ)) k := by
  rcases h with psk | ⟨τ,j,hτ,fire,packet,ss⟩
  · exact Or.inl psk
  · exact Or.inr ⟨τ,j,hτ,fire,carry check sorted packet,ss⟩

private theorem start31 {i σ} (fire : Execution.Fired T ex i R[31] σ) :
    FromI ex (cls ((stateOut 31).inst σ)) := by
  refine ⟨σ,i,fire.sorted,Or.inl fire,?_⟩
  exact Pattern.field_mem Transcripts.laws σ fire.sorted (stateOut 31) rfl (by decide +kernel) request
    R[31].conclusions[1].args[0] (by decide +kernel) (by decide +kernel)

private theorem start54 {i σ} (fire : Execution.Fired T ex i R[54] σ) :
    FromI ex (cls ((stateOut 54).inst σ)) := by
  refine ⟨σ,i,fire.sorted,Or.inr fire,?_⟩
  exact Pattern.field_mem Transcripts.laws σ fire.sorted (stateOut 54) rfl (by decide +kernel) request
    R[54].conclusions[1].args[0] (by decide +kernel) (by decide +kernel)

private theorem start32 {i σ} (fire : Execution.Fired T ex i R[32] σ) :
    FromR ex (cls ((stateOut 32).inst σ)) (cls (R[32].conclusions[0].args[10].inst σ)) := by
  apply Or.inr; refine ⟨σ,i,fire.sorted,Or.inl fire,?_,rfl⟩
  exact Pattern.field_mem Transcripts.laws σ fire.sorted (stateOut 32) rfl (by decide +kernel) request
    R[32].premises[5].args[0] (by decide +kernel) (by decide +kernel)

private theorem start55 {i σ} (fire : Execution.Fired T ex i R[55] σ) :
    FromR ex (cls ((stateOut 55).inst σ)) (cls (R[32].conclusions[0].args[10].inst σ)) := by
  apply Or.inr; refine ⟨σ,i,fire.sorted,Or.inr fire,?_,rfl⟩
  exact Pattern.field_mem Transcripts.laws σ fire.sorted (stateOut 55) rfl (by decide +kernel) request
    R[55].premises[5].args[0] (by decide +kernel) (by decide +kernel)

theorem run33 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[33] σ) :
    FromI ex (cls ((stateOut 33).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[33].premises[0] (List.getElem_mem ..) 16 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[31],R[31].conclusions[0]),(R[46],R[46].conclusions[0]),(R[54],R[54].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := start31 prior
    have st : cls ((stateOut 31).inst τ) = cls ((stateIn 33).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 33) (b := stateOut 33) (by decide +kernel) fire.sorted old
  · have eqKey := Option.some.inj (congrArg (fun f => f.args[9]?) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at eqKey
    obtain ⟨k,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh k at value
    rw [value] at eqKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eqKey
  · have old := start54 prior
    have st : cls ((stateOut 54).inst τ) = cls ((stateIn 33).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 33) (b := stateOut 33) (by decide +kernel) fire.sorted old

theorem run56 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[56] σ) :
    FromI ex (cls ((stateOut 56).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[56].premises[0] (List.getElem_mem ..) 16 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[31],R[31].conclusions[0]),(R[46],R[46].conclusions[0]),(R[54],R[54].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := start31 prior
    have st : cls ((stateOut 31).inst τ) = cls ((stateIn 56).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 56) (b := stateOut 56) (by decide +kernel) fire.sorted old
  · have eqKey := Option.some.inj (congrArg (fun f => f.args[9]?) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at eqKey
    obtain ⟨k,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh k at value
    rw [value] at eqKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eqKey
  · have old := start54 prior
    have st : cls ((stateOut 54).inst τ) = cls ((stateIn 56).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 56) (b := stateOut 56) (by decide +kernel) fire.sorted old

theorem run34 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[34] σ) :
    FromI ex (cls ((stateOut 34).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[34].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := run33 valid prior
    have st : cls ((stateOut 33).inst τ) = cls ((stateIn 34).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 34) (b := stateOut 34) (by decide +kernel) fire.sorted old
  · have eqKey := Option.some.inj (congrArg (fun f => f.args[9]?) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at eqKey
    obtain ⟨k,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh k at value
    rw [value] at eqKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eqKey
  · have old := run56 valid prior
    have st : cls ((stateOut 56).inst τ) = cls ((stateIn 34).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 34) (b := stateOut 34) (by decide +kernel) fire.sorted old

theorem run38 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[38] σ) :
    FromI ex (cls ((stateOut 38).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[38].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := run33 valid prior
    have st : cls ((stateOut 33).inst τ) = cls ((stateIn 38).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 38) (b := stateOut 38) (by decide +kernel) fire.sorted old
  · have eqKey := Option.some.inj (congrArg (fun f => f.args[9]?) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at eqKey
    obtain ⟨k,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh k at value
    rw [value] at eqKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eqKey
  · have old := run56 valid prior
    have st : cls ((stateOut 56).inst τ) = cls ((stateIn 38).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 38) (b := stateOut 38) (by decide +kernel) fire.sorted old

theorem run57 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[57] σ) :
    FromI ex (cls ((sentBag 57).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[57].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := run33 valid prior
    have st : cls ((stateOut 33).inst τ) = cls ((stateIn 57).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 57) (b := sentBag 57) (by decide +kernel) fire.sorted old
  · have eqKey := Option.some.inj (congrArg (fun f => f.args[9]?) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at eqKey
    obtain ⟨k,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh k at value
    rw [value] at eqKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl eqKey
  · have old := run56 valid prior
    have st : cls ((stateOut 56).inst τ) = cls ((stateIn 57).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 57) (b := sentBag 57) (by decide +kernel) fire.sorted old

theorem run36 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[36] σ) :
    FromI ex (cls ((stateOut 36).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[36].premises[0] (List.getElem_mem ..) 16 "SENT_DIGEST" rfl
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have old := run34 valid prior
    have st : cls ((stateOut 34).inst τ) = cls ((stateIn 36).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 36) (b := stateOut 36) (by decide +kernel) fire.sorted old

theorem run43 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[43] σ) :
    FromI ex (cls ((sentBag 43).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[43].premises[0] (List.getElem_mem ..) 16 "READY_MUTAUTH" rfl
  change ep ∈ [(R[36],R[36].conclusions[0]),(R[38],R[38].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have old := run36 valid prior
    have st : cls ((stateOut 36).inst τ) = cls ((stateIn 43).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 43) (b := sentBag 43) (by decide +kernel) fire.sorted old
  · have old := run38 valid prior
    have st : cls ((stateOut 38).inst τ) = cls ((stateIn 43).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    rw [st] at old
    exact carryI (a := stateIn 43) (b := sentBag 43) (by decide +kernel) fire.sorted old

theorem run35 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[35] σ) :
    FromR ex (cls ((stateOut 35).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[35].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := start32 prior
    have st : cls ((stateOut 32).inst τ) = cls ((stateIn 35).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (R[32].conclusions[0].args[10].inst τ) = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 35) (b := stateOut 35) (by decide +kernel) fire.sorted old
  · apply Or.inl
    have eqKey := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    change cls (.app "hmac" [fresh τ "key",lit "salt_o"]) = cls (v σ "handshake_secret") at eqKey
    rw [← eqKey]
    exact PskFinish.shared valid prior R[49].premises[1] (List.getElem_mem ..) rfl rfl
  · have old := start55 prior
    have st : cls ((stateOut 55).inst τ) = cls ((stateIn 35).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (R[32].conclusions[0].args[10].inst τ) = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 35) (b := stateOut 35) (by decide +kernel) fire.sorted old

theorem run39 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[39] σ) :
    FromR ex (cls ((stateOut 39).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[39].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[32],R[32].conclusions[0]),(R[49],R[49].conclusions[0]),(R[55],R[55].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have old := start32 prior
    have st : cls ((stateOut 32).inst τ) = cls ((stateIn 39).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (R[32].conclusions[0].args[10].inst τ) = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 39) (b := stateOut 39) (by decide +kernel) fire.sorted old
  · apply Or.inl
    have eqKey := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    change cls (.app "hmac" [fresh τ "key",lit "salt_o"]) = cls (v σ "handshake_secret") at eqKey
    rw [← eqKey]
    exact PskFinish.shared valid prior R[49].premises[1] (List.getElem_mem ..) rfl rfl
  · have old := start55 prior
    have st : cls ((stateOut 55).inst τ) = cls ((stateIn 39).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (R[32].conclusions[0].args[10].inst τ) = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 39) (b := stateOut 39) (by decide +kernel) fire.sorted old

theorem run37 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[37] σ) :
    FromR ex (cls ((stateOut 37).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[37].premises[0] (List.getElem_mem ..) 14 "ACK_DIGEST" rfl
  change ep ∈ [(R[35],R[35].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have old := run35 valid prior
    have st : cls ((stateOut 35).inst τ) = cls ((stateIn 37).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (v τ "handshake_secret") = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 37) (b := stateOut 37) (by decide +kernel) fire.sorted old

theorem run44 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[44] σ) :
    FromR ex (cls ((acceptedBag 44 16).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[44].premises[0] (List.getElem_mem ..) 14 "READY_MUTAUTH" rfl
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[39],R[39].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have old := run37 valid prior
    have st : cls ((stateOut 37).inst τ) = cls ((stateIn 44).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (v τ "handshake_secret") = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 44) (b := acceptedBag 44 16) (by decide +kernel) fire.sorted old
  · have old := run39 valid prior
    have st : cls ((stateOut 39).inst τ) = cls ((stateIn 44).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (v τ "handshake_secret") = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 44) (b := acceptedBag 44 16) (by decide +kernel) fire.sorted old

theorem run58 (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[58] σ) :
    FromR ex (cls ((acceptedBag 58 15).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[58].premises[0] (List.getElem_mem ..) 14 "READY_MUTAUTH" rfl
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[39],R[39].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have old := run37 valid prior
    have st : cls ((stateOut 37).inst τ) = cls ((stateIn 58).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (v τ "handshake_secret") = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 58) (b := acceptedBag 58 15) (by decide +kernel) fire.sorted old
  · have old := run39 valid prior
    have st : cls ((stateOut 39).inst τ) = cls ((stateIn 58).inst σ) := Option.some.inj (congrArg (fun f => f.args[8]?) eq)
    have ss : cls (v τ "handshake_secret") = cls (v σ "handshake_secret") := Option.some.inj (congrArg (fun f => f.args[10]?) eq)
    rw [st,ss] at old
    exact carryR (a := stateIn 58) (b := acceptedBag 58 15) (by decide +kernel) fire.sorted old

end composition_spdm_fix.HandshakeHistory
