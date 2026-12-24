import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.FinishRecord

namespace spdm_psk_auth.mutual_authentication
open Tamarin.Semantics GroundExecution PskProtection Finish
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private abbrev row (s : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨s,false,xs⟩
private theorem freshBuilt {tr : Trace FV PV E} {t r σ} (prior : FiringAt T tr t r σ) (s : String) :
    (σ ⟨s,.fresh⟩).Built T.sig := by
  obtain ⟨n,value⟩ := prior.sorted ⟨s,.fresh⟩
  exact value ▸ (Value.fresh n).built

theorem proof : spdm_psk_auth.mutual_authentication := by
  intro tr adm θ _ sid _ tid _ secret _ transcript _ role _ t commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action (T := T) valid
    (f := row "CommitMutAuth" [cls sid,cls tid,cls secret,cls transcript,cls role]) commit
  change ep ∈ [(R[20],R[20].actions[7]),(R[21],R[21].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨τ,k,lt,sent,ss,macEq⟩ := responder valid fire
    have bag := record valid adm fire sent macEq
    have roleEq : cls (lit "Resp") = cls role := Option.some.inj (congrArg (fun f => f.args[4]?) same)
    have secretEq := ss.trans (show cls (handshake σ) = cls secret from Option.some.inj (congrArg (fun f => f.args[2]?) same))
    have recEq := bag.trans (show cls (R[20].actions[7].args[3].inst σ) = cls transcript from Option.some.inj (congrArg (fun f => f.args[3]?) same))
    let prior := sent.firingAt valid
    have act := prior.action R[19].actions[6] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (Finish.fresh τ "sid"),cls (Finish.fresh τ "tid"),
      cls (derived τ),cls (R[19].actions[6].args[3].inst τ),cls (lit "Init")]) _ at act
    rw [secretEq,recEq] at act
    refine ⟨Finish.fresh τ "sid",freshBuilt prior _,Finish.fresh τ "tid",freshBuilt prior _,lit "Init",(Value.pub "Init").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      exact distinctFreeMessages (lit "Resp") (lit "Init") rfl rfl (by decide) (roleEq.trans (Msg.cls_eq_iff.mpr eq))
  · obtain ⟨τ,k,lt,sent,ss,bag⟩ := initiator valid fire
    have roleEq : cls (lit "Init") = cls role := Option.some.inj (congrArg (fun f => f.args[4]?) same)
    have secretEq := ss.trans (show cls (handshake σ) = cls secret from Option.some.inj (congrArg (fun f => f.args[2]?) same))
    have recEq := bag.trans (show cls (R[21].actions[6].args[3].inst σ) = cls transcript from Option.some.inj (congrArg (fun f => f.args[3]?) same))
    let prior := sent.firingAt valid
    have act := prior.action R[20].actions[6] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "RunningMutAuth" [cls (Finish.fresh τ "sid"),cls (Finish.fresh τ "tidR"),
      cls (handshake τ),cls (R[20].actions[6].args[3].inst τ),cls (lit "Resp")]) _ at act
    rw [secretEq,recEq] at act
    refine ⟨Finish.fresh τ "sid",freshBuilt prior _,Finish.fresh τ "tidR",freshBuilt prior _,lit "Resp",(Value.pub "Resp").built,
      ((k+1 : Nat) : Rat),?_,?_,act⟩
    · change ((k+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      exact distinctFreeMessages (lit "Init") (lit "Resp") rfl rfl (by decide) (roleEq.trans (Msg.cls_eq_iff.mpr eq))

#tamarin_check_axioms proof
end spdm_psk_auth.mutual_authentication

