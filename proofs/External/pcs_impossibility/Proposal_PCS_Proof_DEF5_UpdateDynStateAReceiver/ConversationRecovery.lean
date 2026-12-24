import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.RootContinuity

namespace Proposal.ConversationRecovery
open Tamarin.Semantics GroundExecution ConversationKeys ConversationSessions CompromiseHistory RootContinuity
open MarkedRoots (atArg)
set_option maxHeartbeats 2600000

private def sendKind : Side → Update | .a => .aSend | .b => .bSend
private abbrev sendAction (side : Side) (σ : GSubst FV PV) := row side.sender (session σ ++ [cls (old σ),cls (next σ)])

private theorem oldAt {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex)
    (u : Occurrence ex) (side : Side) (role : u.kind.side = side) (m : Moment) {i f}
    (seen : ex.trace.actionOccursAt f i) (name : f.name = m.name side)
    (c : Start ex) (started : time c.index ≤ i) (atStart : f.args[0]? = some (sid c.env))
    (marked : a.has (atArg f m.slot)) (before : i < time u.index) (same : sid u.env = sid c.env) : a.has (cls (old u.env)) := by
  let p := u.kind.premise
  have mem : p ∈ u.kind.rule.premises := by cases h : u.kind <;> simp only [p,h] <;> decide +kernel
  have hn : p.name = side.state := by rw [← role]; cases h : u.kind <;> simp only [p,h] <;> rfl
  have lin : p.persistent = false := by cases h : u.kind <;> simp only [p,h] <;> rfl
  have index : (p.inst E u.env).args[0]? = some (sid c.env) := by
    rw [← same]
    cases h : u.kind <;> simp only [p,h] <;> rfl
  have h := later valid a side m seen name c started atStart marked (u.fire.firingAt valid) before p mem hn lin index
  have eq : atArg (p.inst E u.env) 5 = cls (old u.env) := by cases hu : u.kind <;> simp only [p,hu] <;> rfl
  exact eq ▸ h

private theorem afterSend {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex)
    (s : Side) {i σ} (send : Execution.Fired T ex i (sendKind s).rule σ) (marked : a.has (cls (next σ)))
    (u : Occurrence ex) (role : u.kind.side = s) (before : i < u.index) (same : sid σ = sid u.env) : a.has (cls (old u.env)) := by
  let source : Occurrence ex := ⟨sendKind s,i,σ,send⟩
  obtain ⟨c,prior,sidEq,_⟩ := source.created valid
  have action : ex.trace.actionOccursAt (sendAction s σ) (time i) := by
    cases s with
    | a => exact (send.firingAt valid).action R[3].actions[0] (List.getElem_mem ..)
    | b => exact (send.firingAt valid).action R[5].actions[0] (List.getElem_mem ..)
  apply oldAt valid a u s role .sending action rfl c (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.le_of_lt prior)))
    (congrArg some sidEq.symm) marked (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) (same.symm.trans sidEq.symm)

private theorem fromCreation {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff}
    (u : Occurrence ex) (c : Start ex) (quiet : Quiet ex cutoff (parties u.env))
    (after : cutoff ≤ c.index) (before : c.index < u.index) (same : sid c.env = sid u.env)
    (ids : parties c.env = parties u.env) {t} (known : ex.trace.actionOccursAt (row "AttackerKnows" [cls (old u.env)]) t) : False := by
  cases c with | mk k j σ fire =>
  cases k with
  | copiedA => exact noCreationA valid quiet fire ids
  | copiedB => exact noCreationB valid quiet fire ids
  | honest =>
    let a : Marker ex := ⟨.created,j,σ,fire⟩
    let c : Start ex := ⟨.honest,j,σ,fire⟩
    have action := (fire.firingAt valid).action R[2].actions[1] (List.getElem_mem ..)
    have root : a.has (cls (initial σ)) := (a.pair ..).mpr (Or.inl ((a.fresh fire "rk").mpr rfl))
    have protectedRoot := oldAt valid a u u.kind.side rfl .creation action rfl c (Std.le_refl _) rfl root
      (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ before)) same.symm
    exact SessionQuiet.privateRoot valid a (ids.symm ▸ quiet.session) after known protectedRoot

private theorem bAdvanced {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : SessionQuiet ex cutoff ids) {i σ} (recv : Execution.Fired T ex i R[6] σ) (who : parties σ = ids) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[5] τ ∧ sid τ = sid σ ∧ cls (next τ) = cls (next σ) := by
  obtain ⟨ep,he,τ,j,lt,src,data⟩ := recv.origin valid R[6].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1]),(R[14],R[14].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨j,τ,lt,src,Option.some.inj (field data 0),Option.some.inj (field data 6)⟩
  · have eq : parties τ = parties σ := congrArg (fun f : GFact FV PV E => fromArgs f.args 1) data
    exact (SessionQuiet.noCopyB valid quiet src R[14].premises[0] (List.getElem_mem ..) rfl (eq.trans who)).elim

theorem sameSession {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ j τ} (send : Execution.Fired T ex i R[3] σ) (recv : Execution.Fired T ex j R[6] τ) (u : Occurrence ex)
    (ij : i < j) (ju : j < u.index) (first : parties σ = parties u.env) (second : parties τ = parties u.env)
    (su : sid σ = sid u.env) (ru : sid τ = sid u.env) (quiet : SessionQuiet ex i (parties u.env))
    {t} (known : ex.trace.actionOccursAt (row "AttackerKnows" [cls (old u.env)]) t) : False := by
  let a : Marker ex := ⟨.sent,i,σ,send⟩
  have start : a.has (cls (next σ)) := (a.pair ..).mpr (Or.inr rfl)
  apply SessionQuiet.privateRoot valid a (first.symm ▸ quiet) (Nat.le_refl _) known
  cases mode : u.kind.side with
  | a => exact afterSend valid a .a send start u mode (by omega) su
  | b =>
    have oldA := afterSend valid a .a send start (⟨.aReceive,j,τ,recv⟩ : Occurrence ex) rfl ij (su.trans ru.symm)
    have nextA : a.has (cls (next τ)) := (a.pair ..).mpr (Or.inl oldA)
    obtain ⟨v,ν,lt,src,who,key⟩ := bAdvanced valid quiet recv second
    exact afterSend valid a .b src (key.symm ▸ nextA) u mode (by omega) (who.trans ru)


/-- After A has sent and then received, both live endpoint states contain a
fresh leaf from the honest A send. A later session has its own fresh initial
leaf. Neither can occur in an attacker knowledge event under these assumptions. -/
theorem recovered {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ j τ} (send : Execution.Fired T ex i R[3] σ) (recv : Execution.Fired T ex j R[6] τ) (u : Occurrence ex)
    (ij : i < j) (ju : j < u.index) (first : parties σ = parties u.env) (second : parties τ = parties u.env)
    (quiet : Quiet ex i (parties u.env)) {t} (known : ex.trace.actionOccursAt (row "AttackerKnows" [cls (old u.env)]) t) : False := by
  obtain ⟨c,cu,sidU,idsU⟩ := u.created valid
  by_cases recent : i ≤ c.index
  · exact fromCreation valid u c quiet recent cu sidU idsU known
  have before : c.index < i := by omega
  let s : Occurrence ex := ⟨.aSend,i,σ,send⟩
  let r : Occurrence ex := ⟨.aReceive,j,τ,recv⟩
  obtain ⟨b,bs,sidS,idsS⟩ := s.created valid
  obtain ⟨d,dr,sidR,idsR⟩ := r.created valid
  have su : sid σ = sid u.env := SessionOrder.sameActive adm valid s u b c (Nat.lt_trans ij ju) before bs sidS sidU first idsS idsU
  have ru : sid τ = sid u.env := SessionOrder.sameActive adm valid r u d c ju (Nat.lt_trans before ij) dr sidR sidU second idsR idsU
  exact sameSession valid send recv u ij ju first second su ru quiet.session known

end Proposal.ConversationRecovery
