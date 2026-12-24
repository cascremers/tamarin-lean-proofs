import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.ConversationSessions

namespace Proposal.SessionOrder
open Tamarin.Semantics GroundExecution ConversationKeys ConversationSessions
set_option maxHeartbeats 2000000
abbrev natSyms : TamarinDyLean.NatSyms T.sig := by intro h; contradiction
theorem freshBuilt {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (v : String) : (fr σ v).Built T.sig :=
  T.built_term natSyms fire.sorted (.var ⟨v,.fresh⟩) rfl
private def pairTerm (x y : TheoryTerm) : TheoryTerm := .app "pair" [x,y]
private def initTerm := pairTerm (.var ⟨"rk",.fresh⟩) (.var ⟨"next_rk",.fresh⟩)
private def nextTerm := pairTerm (pairTerm (.var ⟨"old_keys",.msg⟩) (.var ⟨"latest",.msg⟩)) (.var ⟨"new_rootkey",.fresh⟩)

/-- The published sequential-session restrictions exclude an ordinary update
to a superseded session after another session was created for these devices. -/
theorem excludes {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (a b : Start ex) (u : Occurrence ex) (ab : a.index < b.index) (bu : b.index < u.index)
    (same : sid a.env = sid u.env) (ids : parties a.env = parties u.env) (other : parties b.env = parties u.env) : False := by
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have one := a.seen valid
  have two := b.seen valid
  have active := u.mode valid
  change ex.trace.actionOccursAt (row "CreateDynamicState" ((sid a.env :: parties a.env) ++ [cls (initial a.env)])) _ at one
  change ex.trace.actionOccursAt (row "CreateDynamicState" ((sid b.env :: parties b.env) ++ [cls (initial b.env)])) _ at two
  change ex.trace.actionOccursAt (row u.kind.mode ((sid u.env :: parties u.env) ++ [cls (next u.env)])) _ at active
  rw [ids] at one
  rw [other] at two
  rw [← same] at active
  have tab : time a.index < time b.index := Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ ab)
  have tbu : time b.index < time u.index := Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ bu)
  have argA := T.built_term natSyms a.fire.sorted initTerm (by decide)
  have argB := T.built_term natSyms b.fire.sorted initTerm (by decide)
  have argU := T.built_term natSyms u.fire.sorted nextTerm (by decide)
  have applyLaw (law : ∀ (s : M) (_ : s.Built T.sig) (s' : M) (_ : s'.Built T.sig)
      (ua : M) (_ : ua.Built T.sig) (da : M) (_ : da.Built T.sig) (ub : M) (_ : ub.Built T.sig) (db : M) (_ : db.Built T.sig)
      (r : M) (_ : r.Built T.sig) (r' : M) (_ : r'.Built T.sig) (k : M) (_ : k.Built T.sig) (i j l : Rat),
      ((((ex.trace.actionOccursAt (row "CreateDynamicState" [cls s,cls ua,cls da,cls ub,cls db,cls r]) i ∧
        ex.trace.actionOccursAt (row "CreateDynamicState" [cls s',cls ua,cls da,cls ub,cls db,cls r']) j) ∧ i < j) ∧
        ex.trace.actionOccursAt (row u.kind.mode [cls s,cls ua,cls da,cls ub,cls db,cls k]) l) ∧ j < l) → False) : False :=
    law (fr a.env "sid") (freshBuilt a.fire _) (fr b.env "sid") (freshBuilt b.fire _)
      _ (freshBuilt u.fire "uidA") _ (freshBuilt u.fire "idA") _ (freshBuilt u.fire "uidB") _ (freshBuilt u.fire "idB")
      _ argA _ argB _ argU _ _ _ ⟨⟨⟨⟨one,two⟩,tab⟩,active⟩,tbu⟩
  apply applyLaw
  cases h : u.kind with
  | aSend | bSend => exact adm Proposal.SequentialSessions_Sending.deep (List.getElem_mem (l := T.restrictions) (n := 8) (by decide)) θ env.sorted
  | aReceive | bReceive => exact adm Proposal.SequentialSessions_Receiving.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ env.sorted

theorem sameActive {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (u v : Occurrence ex) (a b : Start ex) (uv : u.index < v.index) (bu : b.index < u.index)
    (au : a.index < u.index) (sidU : sid a.env = sid u.env) (sidV : sid b.env = sid v.env)
    (same : parties u.env = parties v.env) (idsU : parties a.env = parties u.env) (idsV : parties b.env = parties v.env) :
    sid u.env = sid v.env := by
  rcases Nat.lt_trichotomy a.index b.index with ab | eq | ba
  · exact (excludes adm valid a b u ab bu sidU idsU (idsV.trans same.symm)).elim
  · exact sidU.symm.trans ((a.sameSid valid b eq).trans sidV)
  · exact (excludes adm valid b a v ba (by omega) sidV idsV (idsU.trans same)).elim

end Proposal.SessionOrder
