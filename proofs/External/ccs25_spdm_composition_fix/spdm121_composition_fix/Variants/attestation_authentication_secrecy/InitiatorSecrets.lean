import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ExchangeSecret
namespace composition_spdm_fix.ExchangeSecret
open Tamarin.Semantics GroundExecution Options DHKeys TupleTags
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

abbrev field (i : Nat) (f : GFact FV PV E) := f.args[i]?
abbrev major (σ : GSubst FV PV) := v σ "handshake_secret"
abbrev markedSecret (ex : Exe) (m : Message) := DHObservation.marked (view (selected ex) (cls m)) = true
abbrev Keys (ex : Exe) (publicKey : Q) (σ : GSubst FV PV) := ∀ (key : Message),
  Credential.Protected ex.trace (cls key) → publicKey = cls (.app "pk" [key]) →
  markedSecret ex (major σ)

private theorem afterExchange (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"AFTER_KE"⟩ : Tag).holds (p.inst E σ).args)
    {publicKey : Q} (pk : field 4 (p.inst E σ) = some publicKey)
    (priv : field 9 (p.inst E σ) = some (cls (fresh σ "privKey")))
    (hs : field 12 (p.inst E σ) = some (cls (major σ))) : Keys ex publicKey σ := by
  intro key sec pubEq
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire p mem 16 "AFTER_KE" stage
  rw [name] at he
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals have publicEq := (Option.some.inj ((congrArg (field 4) eq).trans pk)).trans pubEq
  all_goals have majorEq := Option.some.inj ((congrArg (field 12) eq).trans hs)
  · have marked := hidden33 valid adm prior sec publicEq
    change cls (R[33].conclusions[0].args[12].inst τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked
  · have bad := Option.some.inj ((congrArg (field 9) eq).trans priv)
    change cls (lit "NULL") = cls (fresh σ "privKey") at bad
    obtain ⟨n,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh n at value
    rw [value] at bad
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl bad
  · have marked := hidden56 valid adm prior sec publicEq
    change cls (R[56].conclusions[0].args[12].inst τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked


private theorem afterDigest (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"SENT_DIGEST"⟩ : Tag).holds (p.inst E σ).args)
    {publicKey : Q} (pk : field 4 (p.inst E σ) = some publicKey)
    (priv : field 9 (p.inst E σ) = some (cls (fresh σ "privKey")))
    (hs : field 12 (p.inst E σ) = some (cls (major σ))) : Keys ex publicKey σ := by
  intro key sec pubEq
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire p mem 16 "SENT_DIGEST" stage
  rw [name] at he
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  all_goals have publicEq := (Option.some.inj ((congrArg (field 4) eq).trans pk)).trans pubEq
  all_goals have majorEq := Option.some.inj ((congrArg (field 12) eq).trans hs)
  · have marked := afterExchange valid adm prior R[34].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked

private theorem ready (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"READY_MUTAUTH"⟩ : Tag).holds (p.inst E σ).args)
    {publicKey : Q} (pk : field 4 (p.inst E σ) = some publicKey)
    (priv : field 9 (p.inst E σ) = some (cls (fresh σ "privKey")))
    (hs : field 12 (p.inst E σ) = some (cls (major σ))) : Keys ex publicKey σ := by
  intro key sec pubEq
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire p mem 16 "READY_MUTAUTH" stage
  rw [name] at he
  change ep ∈ [(R[36],R[36].conclusions[0]),(R[38],R[38].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals have publicEq := (Option.some.inj ((congrArg (field 4) eq).trans pk)).trans pubEq
  all_goals have majorEq := Option.some.inj ((congrArg (field 12) eq).trans hs)
  · have marked := afterDigest valid adm prior R[36].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked
  · have marked := afterExchange valid adm prior R[38].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked

theorem waiting (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"PROCESS_FINISH_REQUEST"⟩ : Tag).holds (p.inst E σ).args)
    {publicKey : Q} (pk : field 4 (p.inst E σ) = some publicKey)
    (priv : field 9 (p.inst E σ) = some (cls (fresh σ "privKey")))
    (hs : field 12 (p.inst E σ) = some (cls (major σ))) : Keys ex publicKey σ := by
  intro key sec pubEq
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire p mem 16 "PROCESS_FINISH_REQUEST" stage
  rw [name] at he
  change ep ∈ [(R[40],R[40].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  all_goals have publicEq := (Option.some.inj ((congrArg (field 4) eq).trans pk)).trans pubEq
  all_goals have majorEq := Option.some.inj ((congrArg (field 12) eq).trans hs)
  · have marked := afterExchange valid adm prior R[40].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked

theorem waitingMutual (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"PROCESS_FINISH_REQUEST_AUTH"⟩ : Tag).holds (p.inst E σ).args)
    {publicKey : Q} (pk : field 4 (p.inst E σ) = some publicKey)
    (priv : field 9 (p.inst E σ) = some (cls (fresh σ "privKey")))
    (hs : field 12 (p.inst E σ) = some (cls (major σ))) : Keys ex publicKey σ := by
  intro key sec pubEq
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire p mem 16 "PROCESS_FINISH_REQUEST_AUTH" stage
  rw [name] at he
  change ep ∈ [(R[43],R[43].conclusions[0]),(R[57],R[57].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals have publicEq := (Option.some.inj ((congrArg (field 4) eq).trans pk)).trans pubEq
  all_goals have majorEq := Option.some.inj ((congrArg (field 12) eq).trans hs)
  · have marked := ready valid adm prior R[43].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked
  · have marked := afterExchange valid adm prior R[57].premises[0] (List.getElem_mem ..) rfl rfl rfl rfl rfl key sec publicEq
    change cls (major τ) = cls (major σ) at majorEq
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true
    rw [← majorEq]
    exact marked

theorem secret_major_init_side.proof : composition_spdm_fix.secret_major_init_side := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ someid _ key _ t n h ⟨u,known⟩
  obtain ⟨event,honest⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "Honest" [cls someid,cls key,cls pk]) n at honest
  obtain ⟨_,sec,pubEq⟩ := Credential.honestKey valid honest
  have clear := (network valid (x := cls secret) known []).2
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretInit" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[42],R[42].actions[5]),(R[45],R[45].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals have peer := Option.some.inj (congrArg (field 4) eq)
  all_goals have ss := Option.some.inj (congrArg (field 5) eq)
  · have marked := waiting valid adm fire R[42].premises[0] (List.getElem_mem ..)
      rfl rfl rfl rfl rfl key sec (peer.trans (pubEq.trans (Msg.cls_app "pk" [key]).symm))
    change cls (major σ) = cls secret at ss
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true at marked
    rw [ss] at marked
    exact Bool.noConfusion (marked.symm.trans clear)
  · have marked := waitingMutual valid adm fire R[45].premises[0] (List.getElem_mem ..)
      rfl rfl rfl rfl rfl key sec (peer.trans (pubEq.trans (Msg.cls_app "pk" [key]).symm))
    change cls (major σ) = cls secret at ss
    change DHObservation.marked (view (selected ex) (cls (major σ))) = true at marked
    rw [ss] at marked
    exact Bool.noConfusion (marked.symm.trans clear)

#tamarin_check_axioms secret_major_init_side.proof

theorem secret_major_init_sidePK.proof : composition_spdm_fix.secret_major_init_sidePK := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clear := (network valid (x := cls secret) known []).2
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretInitPK" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[59],R[59].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨key,_,_,sec,pkEq⟩ := Credential.sharedKey valid fire R[59].premises[1] (List.getElem_mem ..) rfl
  have marked := waitingMutual valid adm fire R[59].premises[0] (List.getElem_mem ..)
  have ss := Option.some.inj (congrArg (field 5) eq)
  change cls (R[59].actions[4].args[5].inst σ) = cls secret at ss
  rw [← ss] at clear
  change DHObservation.marked (view (selected ex) (cls (major σ))) = false at clear
  exact Bool.noConfusion ((marked rfl rfl rfl rfl rfl key sec pkEq).symm.trans clear)

#tamarin_check_axioms secret_major_init_sidePK.proof
end composition_spdm_fix.ExchangeSecret
