import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.ConversationRecovery

namespace Proposal.RecoveryClaim
open Tamarin.Semantics GroundExecution ConversationKeys ConversationSessions CompromiseHistory
set_option maxHeartbeats 2600000

def Disclosed (tr : Trace FV PV E) (t : Rat) (ua da ub db : Q) (deviceA : Prop) :=
  (((∃ key : M, key.Built T.sig ∧ ∃ v, t < v ∧ tr.actionOccursAt (row "CompromiseA" [ua,da,ub,db,cls key]) v) ∨
    (∃ key : M, key.Built T.sig ∧ ∃ v, tr.actionOccursAt (row "CompromiseB" [ua,da,ub,db,cls key]) v)) ∨ deviceA) ∨
    ∃ v, tr.actionOccursAt (row "CompromiseDevice" [ub,db]) v

theorem sessionQuiet {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i ua da ub db extra}
    (absent : ¬ Disclosed ex.trace (time i) ua da ub db extra) : SessionQuiet ex i [ua,da,ub,db] := by
  constructor
  · intro j σ fire ids later
    have act := (fire.firingAt valid).action R[10].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "CompromiseA" (parties σ ++ [cls (old σ)])) _ at act
    rw [ids] at act
    exact absent (.inl (.inl (.inl ⟨old σ,T.built_term SessionOrder.natSyms fire.sorted
      (.app "pair" [.var ⟨"old_keys",.msg⟩,.var ⟨"latest",.msg⟩]) (by decide),time j,
      Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ later),act⟩)))
  · intro j σ fire ids
    have act := (fire.firingAt valid).action R[11].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "CompromiseB" (parties σ ++ [cls (old σ)])) _ at act
    rw [ids] at act
    exact absent (.inl (.inl (.inr ⟨old σ,T.built_term SessionOrder.natSyms fire.sorted
      (.app "pair" [.var ⟨"old_keys",.msg⟩,.var ⟨"latest",.msg⟩]) (by decide),_,act⟩)))
  · intro j σ fire ids
    have act := (fire.firingAt valid).action R[7].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "CompromiseDevice" [cls (fr σ "uid"),cls (fr σ "did")]) _ at act
    rw [ids] at act
    exact absent (.inr ⟨_,act⟩)

theorem quiet {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i ua da ub db}
    (absent : ¬ Disclosed ex.trace (time i) ua da ub db (∃ v, ex.trace.actionOccursAt (row "CompromiseDevice" [ua,da]) v)) :
    Quiet ex i [ua,da,ub,db] := by
  have q := sessionQuiet valid absent
  refine ⟨q.sideA,q.sideB,?_⟩
  intro j σ fire ids
  rcases ids with h | h
  · have act := (fire.firingAt valid).action R[7].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "CompromiseDevice" [cls (fr σ "uid"),cls (fr σ "did")]) _ at act
    rw [h] at act
    exact absent (.inl (.inr ⟨_,act⟩))
  · exact q.deviceB fire h

theorem resolve {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {t2 t3 t4 t5 : Rat} {s1 s2 s3 ua da ub db rk1 rk2 rk3 rk4 rk5 rk6 : Q}
    (ij : t2 < t3) (ju : t3 < t4)
    (sent : ex.trace.actionOccursAt (row "UpdateDynamicStateA_Sender" [s1,ua,da,ub,db,rk1,rk2]) t2)
    (received : ex.trace.actionOccursAt (row "UpdateDynamicStateA_Receiver" [s2,ua,da,ub,db,rk3,rk4]) t3)
    (updated : ex.trace.actionOccursAt (row "ReceiveOrSend" [s3,ua,da,ub,db,rk5,rk6]) t4)
    (known : ex.trace.actionOccursAt (row "AttackerKnows" [rk5]) t5)
    (safe : ∀ i, t2 = time i → Quiet ex i [ua,da,ub,db] ∨ (s1 = s3 ∧ s2 = s3 ∧ SessionQuiet ex i [ua,da,ub,db])) : False := by
  obtain ⟨ep,he,σ,i,send,rfl,fields⟩ := Execution.fired_of_action valid sent
  change ep ∈ [(R[3],R[3].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,recv,rfl,fields'⟩ := Execution.fired_of_action valid received
  change ep ∈ [(R[6],R[6].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨u,rfl,rs⟩ := Occurrence.ofAction valid updated
  let ids := [ua,da,ub,db]
  have first : parties σ = ids := congrArg (fun f : GFact FV PV E => fromArgs f.args 1) fields
  have second : parties τ = ids := congrArg (fun f : GFact FV PV E => fromArgs f.args 1) fields'
  have third : ids = parties u.env := congrArg (fun xs : List Q => fromArgs xs 1) rs
  have key : rk5 = cls (old u.env) := Option.some.inj (congrArg (fun xs : List Q => xs[5]?) rs)
  have lt1 := Nat.lt_of_succ_lt_succ (Rat.natCast_lt_natCast.mp ij)
  have lt2 := Nat.lt_of_succ_lt_succ (Rat.natCast_lt_natCast.mp ju)
  rcases safe i rfl with all | ⟨sid1,sid2,one⟩
  · exact ConversationRecovery.recovered adm valid send recv u lt1 lt2 (first.trans third) (second.trans third)
      (third ▸ all) (key ▸ known)
  · have a : sid σ = s1 := Option.some.inj (field fields 0)
    have b : sid τ = s2 := Option.some.inj (field fields' 0)
    have c : s3 = sid u.env := (List.cons.inj rs).1
    exact ConversationRecovery.sameSession valid send recv u lt1 lt2 (first.trans third) (second.trans third)
      (a.trans (sid1.trans c)) (b.trans (sid2.trans c)) (third ▸ one) (key ▸ known)

end Proposal.RecoveryClaim
