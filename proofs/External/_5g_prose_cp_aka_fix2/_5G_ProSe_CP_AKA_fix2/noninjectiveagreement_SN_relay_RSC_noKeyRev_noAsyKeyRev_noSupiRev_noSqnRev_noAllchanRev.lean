import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SessionPaths

namespace CP_5G_Prose_authentication_protocol.noninjectiveagreement_SN_relay_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags CP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem proof : CP_5G_Prose_authentication_protocol.noninjectiveagreement_SN_relay_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a hmsg_a msg_b hmsg_b msg_t hmsg_t time_i seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases broken : Revealed ex.trace
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (broken))))))
  apply Or.inl
  obtain ⟨ep,he,σ1,i1,fire1,tm1,args1⟩ := Execution.firedTagged valid signature seen
    [⟨2, [.left], "SN"⟩, ⟨2, [.right, .left], "relay"⟩, ⟨2, [.right, .right, .left], "RSC"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl
      · change some (field [.left] (cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t))))) = some (cls (lit "SN"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t))))) = some (cls (lit "relay"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .right, .left] (cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t))))) = some (cls (lit "RSC"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [(sourceTheory.rules[37], sourceTheory.rules[37].actions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  obtain ⟨ep,member,σ2,i2,lt2,fire2,fact2⟩ := fire1.origin valid sourceTheory.rules[37].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[31], sourceTheory.rules[31].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args2 := congrArg (fun f : GFact FV PV E => f.args) fact2
  obtain ⟨ep,member,σ3,i3,lt3,fire3,fact3⟩ := fire2.origin valid sourceTheory.rules[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[28], sourceTheory.rules[28].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args3 := congrArg (fun f : GFact FV PV E => f.args) fact3
  obtain ⟨ep,member,σ5,i5,lt5,fire5,fact5⟩ := fire3.origin valid sourceTheory.rules[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args5 := congrArg (fun f : GFact FV PV E => f.args) fact5
  obtain ⟨ep,member,σ6,i6,lt6,fire6,args6⟩ := sessionTransmission valid broken fire3 sourceTheory.rules[28].premises[1] (List.getElem_mem ..) rfl
    "relayauthresponse" (pair (σ3 ⟨"XRES", .msg⟩) (σ3 ⟨"AT_MAC_UE", .msg⟩)) rfl
  change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ9,i9,lt9,fire9,fact9⟩ := fire5.origin valid sourceTheory.rules[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args9 := congrArg (fun f : GFact FV PV E => f.args) fact9
  obtain ⟨ep,member,σ11,i11,lt11,fire11,fact11⟩ := fire6.origin valid sourceTheory.rules[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[23], sourceTheory.rules[23].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args11 := congrArg (fun f : GFact FV PV E => f.args) fact11
  obtain ⟨ep,member,σ20,i20,lt20,fire20,args20⟩ := sessionTransmission valid broken fire9 sourceTheory.rules[20].premises[3] (List.getElem_mem ..) rfl
    "relaykeyrequest" (pair (σ9 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ9 ⟨"supi", .fresh⟩) (σ9 ⟨"R", .fresh⟩)), (σ9 ⟨"pk_HN", .msg⟩)]) (σ9 ⟨"idHN", .fresh⟩)) (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩)))) rfl
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨ep,member,σ25,i25,lt25,fire25,fact25⟩ := fire11.origin valid sourceTheory.rules[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].conclusions[0])] at member
  obtain rfl := List.mem_singleton.mp member
  have args25 := congrArg (fun f : GFact FV PV E => f.args) fact25
  have field0 := congrArg (fun xs : List Q => xs[1]?) args6
  change some (cls (σ6 ⟨"supi_relay", .fresh⟩)) = some (cls (σ3 ⟨"supi_relay", .msg⟩)) at field0
  have eq2 : cls (σ6 ⟨"supi_relay", .fresh⟩) = cls (σ3 ⟨"supi_relay", .msg⟩) := Option.some.inj field0
  have field3 := congrArg (fun xs : List Q => xs[3]?) args3
  change some (cls (σ3 ⟨"supi_relay", .msg⟩)) = some (cls (σ2 ⟨"supi_relay", .msg⟩)) at field3
  have eq5 : cls (σ3 ⟨"supi_relay", .msg⟩) = cls (σ2 ⟨"supi_relay", .msg⟩) := Option.some.inj field3
  have field6 := congrArg (fun xs : List Q => xs[3]?) args2
  change some (cls (σ2 ⟨"supi_relay", .msg⟩)) = some (cls (σ1 ⟨"supi_relay", .msg⟩)) at field6
  have eq8 : cls (σ2 ⟨"supi_relay", .msg⟩) = cls (σ1 ⟨"supi_relay", .msg⟩) := Option.some.inj field6
  have field9 := congrArg (fun xs : List Q => xs[1]?) args1
  change some (cls (σ1 ⟨"supi_relay", .msg⟩)) = some (cls msg_b) at field9
  have eq11 : cls (σ1 ⟨"supi_relay", .msg⟩) = cls msg_b := Option.some.inj field9
  have eq12 : cls (σ6 ⟨"supi_relay", .fresh⟩) = cls msg_b := (((eq2.trans eq5).trans eq8).trans eq11)
  have field13 := congrArg (fun xs : List Q => xs[2]?) args6
  change some (cls (σ6 ⟨"idSN", .fresh⟩)) = some (cls (σ3 ⟨"idSN", .fresh⟩)) at field13
  have eq15 : cls (σ6 ⟨"idSN", .fresh⟩) = cls (σ3 ⟨"idSN", .fresh⟩) := Option.some.inj field13
  have field16 := congrArg (fun xs : List Q => xs[1]?) args3
  change some (cls (σ3 ⟨"idSN", .fresh⟩)) = some (cls (σ2 ⟨"idSN", .fresh⟩)) at field16
  have eq18 : cls (σ3 ⟨"idSN", .fresh⟩) = cls (σ2 ⟨"idSN", .fresh⟩) := Option.some.inj field16
  have field19 := congrArg (fun xs : List Q => xs[1]?) args2
  change some (cls (σ2 ⟨"idSN", .fresh⟩)) = some (cls (σ1 ⟨"idSN", .fresh⟩)) at field19
  have eq21 : cls (σ2 ⟨"idSN", .fresh⟩) = cls (σ1 ⟨"idSN", .fresh⟩) := Option.some.inj field19
  have field22 := congrArg (fun xs : List Q => xs[0]?) args1
  change some (cls (σ1 ⟨"idSN", .fresh⟩)) = some (cls msg_a) at field22
  have eq24 : cls (σ1 ⟨"idSN", .fresh⟩) = cls msg_a := Option.some.inj field22
  have eq25 : cls (σ6 ⟨"idSN", .fresh⟩) = cls msg_a := (((eq15.trans eq18).trans eq21).trans eq24)
  have field26 := congrArg (fun xs : List Q => xs[2]?) args1
  change some (cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ1 ⟨"RSC", .msg⟩))))) = some (cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t)))) at field26
  have eq28 : cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ1 ⟨"RSC", .msg⟩)))) = cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t))) := Option.some.inj field26
  have eq29 : cls (pair (lit "relay") (pair (lit "RSC") msg_t)) = cls (pair (lit "relay") (pair (lit "RSC") (σ1 ⟨"RSC", .msg⟩))) := (parts eq28.symm).2
  have eq30 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ1 ⟨"RSC", .msg⟩)) := (parts eq29).2
  have eq31 : cls msg_t = cls (σ1 ⟨"RSC", .msg⟩) := (parts eq30).2
  have field32 := congrArg (fun xs : List Q => xs[5]?) args2
  change some (cls (σ2 ⟨"RSC", .msg⟩)) = some (cls (σ1 ⟨"RSC", .msg⟩)) at field32
  have eq34 : cls (σ2 ⟨"RSC", .msg⟩) = cls (σ1 ⟨"RSC", .msg⟩) := Option.some.inj field32
  have field35 := congrArg (fun xs : List Q => xs[5]?) args3
  change some (cls (σ3 ⟨"RSC", .msg⟩)) = some (cls (σ2 ⟨"RSC", .msg⟩)) at field35
  have eq37 : cls (σ3 ⟨"RSC", .msg⟩) = cls (σ2 ⟨"RSC", .msg⟩) := Option.some.inj field35
  have field38 := congrArg (fun xs : List Q => xs[5]?) args5
  change some (cls (σ5 ⟨"RSC", .msg⟩)) = some (cls (σ3 ⟨"RSC", .msg⟩)) at field38
  have eq40 : cls (σ5 ⟨"RSC", .msg⟩) = cls (σ3 ⟨"RSC", .msg⟩) := Option.some.inj field38
  have field41 := congrArg (fun xs : List Q => xs[5]?) args9
  change some (cls (σ9 ⟨"RSC", .msg⟩)) = some (cls (σ5 ⟨"RSC", .msg⟩)) at field41
  have eq43 : cls (σ9 ⟨"RSC", .msg⟩) = cls (σ5 ⟨"RSC", .msg⟩) := Option.some.inj field41
  have field44 := congrArg (fun xs : List Q => xs[3]?) args20
  change some (cls (pair (lit "relaykeyrequest") (pair (σ20 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ20 ⟨"supi", .fresh⟩) (σ20 ⟨"R", .fresh⟩)), (σ20 ⟨"pk_HN", .msg⟩)]) (σ20 ⟨"idHN", .fresh⟩)) (pair (σ20 ⟨"RSC", .fresh⟩) (σ20 ⟨"Nonce1", .msg⟩)))))) = some (cls (pair (lit "relaykeyrequest") (pair (σ9 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ9 ⟨"supi", .fresh⟩) (σ9 ⟨"R", .fresh⟩)), (σ9 ⟨"pk_HN", .msg⟩)]) (σ9 ⟨"idHN", .fresh⟩)) (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩)))))) at field44
  have eq46 : cls (pair (lit "relaykeyrequest") (pair (σ20 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ20 ⟨"supi", .fresh⟩) (σ20 ⟨"R", .fresh⟩)), (σ20 ⟨"pk_HN", .msg⟩)]) (σ20 ⟨"idHN", .fresh⟩)) (pair (σ20 ⟨"RSC", .fresh⟩) (σ20 ⟨"Nonce1", .msg⟩))))) = cls (pair (lit "relaykeyrequest") (pair (σ9 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ9 ⟨"supi", .fresh⟩) (σ9 ⟨"R", .fresh⟩)), (σ9 ⟨"pk_HN", .msg⟩)]) (σ9 ⟨"idHN", .fresh⟩)) (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩))))) := Option.some.inj field44
  have eq47 : cls (pair (σ9 ⟨"transactionid", .msg⟩) (pair (pair (.app "aenc" [(pair (σ9 ⟨"supi", .fresh⟩) (σ9 ⟨"R", .fresh⟩)), (σ9 ⟨"pk_HN", .msg⟩)]) (σ9 ⟨"idHN", .fresh⟩)) (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩)))) = cls (pair (σ20 ⟨"transactionid", .fresh⟩) (pair (pair (.app "aenc" [(pair (σ20 ⟨"supi", .fresh⟩) (σ20 ⟨"R", .fresh⟩)), (σ20 ⟨"pk_HN", .msg⟩)]) (σ20 ⟨"idHN", .fresh⟩)) (pair (σ20 ⟨"RSC", .fresh⟩) (σ20 ⟨"Nonce1", .msg⟩)))) := (parts eq46.symm).2
  have eq48 : cls (pair (pair (.app "aenc" [(pair (σ9 ⟨"supi", .fresh⟩) (σ9 ⟨"R", .fresh⟩)), (σ9 ⟨"pk_HN", .msg⟩)]) (σ9 ⟨"idHN", .fresh⟩)) (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩))) = cls (pair (pair (.app "aenc" [(pair (σ20 ⟨"supi", .fresh⟩) (σ20 ⟨"R", .fresh⟩)), (σ20 ⟨"pk_HN", .msg⟩)]) (σ20 ⟨"idHN", .fresh⟩)) (pair (σ20 ⟨"RSC", .fresh⟩) (σ20 ⟨"Nonce1", .msg⟩))) := (parts eq47).2
  have eq49 : cls (pair (σ9 ⟨"RSC", .msg⟩) (σ9 ⟨"Nonce1", .msg⟩)) = cls (pair (σ20 ⟨"RSC", .fresh⟩) (σ20 ⟨"Nonce1", .msg⟩)) := (parts eq48).2
  have eq50 : cls (σ9 ⟨"RSC", .msg⟩) = cls (σ20 ⟨"RSC", .fresh⟩) := (parts eq49).1
  have field51 := congrArg (fun xs : List Q => xs[0]?) args20
  change some (cls (σ20 ⟨"transactionid", .fresh⟩)) = some (cls (σ9 ⟨"transactionid", .msg⟩)) at field51
  have eq53 : cls (σ20 ⟨"transactionid", .fresh⟩) = cls (σ9 ⟨"transactionid", .msg⟩) := Option.some.inj field51
  have field54 := congrArg (fun xs : List Q => xs[0]?) args9
  change some (cls (σ9 ⟨"transactionid", .msg⟩)) = some (cls (σ5 ⟨"transactionid", .msg⟩)) at field54
  have eq56 : cls (σ9 ⟨"transactionid", .msg⟩) = cls (σ5 ⟨"transactionid", .msg⟩) := Option.some.inj field54
  have field57 := congrArg (fun xs : List Q => xs[0]?) args5
  change some (cls (σ5 ⟨"transactionid", .msg⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field57
  have eq59 : cls (σ5 ⟨"transactionid", .msg⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field57
  have field60 := congrArg (fun xs : List Q => xs[0]?) args6
  change some (cls (σ6 ⟨"transactionid", .fresh⟩)) = some (cls (σ3 ⟨"transactionid", .msg⟩)) at field60
  have eq62 : cls (σ6 ⟨"transactionid", .fresh⟩) = cls (σ3 ⟨"transactionid", .msg⟩) := Option.some.inj field60
  have field63 := congrArg (fun xs : List Q => xs[0]?) args11
  change some (cls (σ11 ⟨"transactionid", .fresh⟩)) = some (cls (σ6 ⟨"transactionid", .fresh⟩)) at field63
  have eq65 : cls (σ11 ⟨"transactionid", .fresh⟩) = cls (σ6 ⟨"transactionid", .fresh⟩) := Option.some.inj field63
  have field66 := congrArg (fun xs : List Q => xs[0]?) args25
  change some (cls (σ25 ⟨"transactionid", .fresh⟩)) = some (cls (σ11 ⟨"transactionid", .fresh⟩)) at field66
  have eq68 : cls (σ25 ⟨"transactionid", .fresh⟩) = cls (σ11 ⟨"transactionid", .fresh⟩) := Option.some.inj field66
  have eq69 : cls (σ20 ⟨"transactionid", .fresh⟩) = cls (σ25 ⟨"transactionid", .fresh⟩) := (((((eq53.trans eq56).trans eq59).trans eq62.symm).trans eq65.symm).trans eq68.symm)
  have same20_25 := fire20.sameAllocation fire25 valid (by decide +kernel) eq69 (List.getElem_mem (n := 0) (by change 0 < 4; decide)) (List.getElem_mem (n := 0) (by change 0 < 4; decide))
  have project71 := congrArg (fun ri : GroundRuleInstance FV PV E => ri.premises[2]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) same20_25
  change some (cls (σ20 ⟨"RSC", .fresh⟩)) = some (cls (σ25 ⟨"RSC", .fresh⟩)) at project71
  have eq73 : cls (σ20 ⟨"RSC", .fresh⟩) = cls (σ25 ⟨"RSC", .fresh⟩) := Option.some.inj project71
  have field74 := congrArg (fun xs : List Q => xs[7]?) args25
  change some (cls (σ25 ⟨"RSC", .fresh⟩)) = some (cls (σ11 ⟨"RSC", .fresh⟩)) at field74
  have eq76 : cls (σ25 ⟨"RSC", .fresh⟩) = cls (σ11 ⟨"RSC", .fresh⟩) := Option.some.inj field74
  have field77 := congrArg (fun xs : List Q => xs[7]?) args11
  change some (cls (σ11 ⟨"RSC", .fresh⟩)) = some (cls (σ6 ⟨"RSC", .fresh⟩)) at field77
  have eq79 : cls (σ11 ⟨"RSC", .fresh⟩) = cls (σ6 ⟨"RSC", .fresh⟩) := Option.some.inj field77
  have eq80 : cls msg_t = cls (σ6 ⟨"RSC", .fresh⟩) := ((((((((eq31.trans eq34.symm).trans eq37.symm).trans eq40.symm).trans eq43.symm).trans eq50).trans eq73).trans eq76).trans eq79)
  have eq81 : cls (pair (lit "RSC") msg_t) = cls (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩)) := TamarinDyLean.cls_app_congr "pair" [] [(lit "RSC"), msg_t] [(lit "RSC"), (σ6 ⟨"RSC", .fresh⟩)] (show [cls (lit "RSC"), cls msg_t] = [cls (lit "RSC"), cls (σ6 ⟨"RSC", .fresh⟩)] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq80) rfl)))
  have eq82 : cls (pair (lit "relay") (pair (lit "RSC") msg_t)) = cls (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "relay"), (pair (lit "RSC") msg_t)] [(lit "relay"), (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩))] (show [cls (lit "relay"), cls (pair (lit "RSC") msg_t)] = [cls (lit "relay"), cls (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq81) rfl)))
  have eq83 : cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t))) = cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩)))) := TamarinDyLean.cls_app_congr "pair" [] [(lit "SN"), (pair (lit "relay") (pair (lit "RSC") msg_t))] [(lit "SN"), (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩)))] (show [cls (lit "SN"), cls (pair (lit "relay") (pair (lit "RSC") msg_t))] = [cls (lit "SN"), cls (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩)))] from (congr (congrArg List.cons rfl) (congr (congrArg List.cons eq82) rfl)))
  have witness := (fire6.firingAt valid).action sourceTheory.rules[26].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt ⟨"Running",false,[cls (σ6 ⟨"supi_relay", .fresh⟩), cls (σ6 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩))))]⟩ ((i6+1 : Nat) : Rat) at witness
  have argsEq : [cls (σ6 ⟨"supi_relay", .fresh⟩), cls (σ6 ⟨"idSN", .fresh⟩), cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") (σ6 ⟨"RSC", .fresh⟩))))] = [cls msg_b, cls msg_a, cls (pair (lit "SN") (pair (lit "relay") (pair (lit "RSC") msg_t)))] := (congr (congrArg List.cons eq12) (congr (congrArg List.cons eq25) (congr (congrArg List.cons eq83.symm) rfl)))
  rw [argsEq] at witness
  exact ⟨((i6+1 : Nat) : Rat), witness⟩

#tamarin_check_axioms proof
end CP_5G_Prose_authentication_protocol.noninjectiveagreement_SN_relay_RSC_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
