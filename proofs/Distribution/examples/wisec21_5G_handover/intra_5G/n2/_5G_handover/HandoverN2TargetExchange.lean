import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetSession

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem targetAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i R[20] σ) (quiet : ¬ ChannelRelease ex (cls (σ cn))) :
    ∃ τ j, Execution.Fired T ex j R[19] τ ∧ cls (τ tran) = cls (σ tran) ∧ cls (τ sid) = cls (σ src) ∧
      cls (tag "NASC" (flag τ)) = cls (msg σ "NASC") := by
  rcases recvOrigin valid used R[20].premises[2] (List.getElem_mem ..) rfl with ⟨ep,found,τ,j,made,args⟩|rev
  · change ep ∈ coreSends at found
    simp only [coreSends,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have raw := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[3]?) args)
    all_goals first
      | exact False.elim ((by decide : "ho_req".toUTF8 ≠ "ho_req_ack".toUTF8) (Amf.tagParts (s := "ho_req") (t := "ho_req_ack") raw).1)
      | exact False.elim ((by decide : "ho_cmd".toUTF8 ≠ "ho_req_ack".toUTF8) (Amf.tagParts (s := "ho_cmd") (t := "ho_req_ack") raw).1)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_req_ack".toUTF8) (Amf.tagParts (s := "MRU") (t := "ho_req_ack") raw).1)
      | exact False.elim (pairNotPublic _ _ _ raw.symm)
      | skip
    have parts := pairParts (pairParts (Amf.tagParts (s := "ho_req_ack") (t := "ho_req_ack") raw).2).2
    exact ⟨τ,j,made,Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args),(pairParts parts.2).2,parts.1⟩
  · exact (quiet rev).elim

theorem peerAtCommand {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {m e}
    (path : CoreCommand ex m e) (quiet : ¬ ChannelRelease ex (cls (e.subst cn))) :
    ∃ τ j, Execution.Fired T ex j R[19] τ ∧ cls (τ tran) = cls e.destination ∧ cls (τ sid) = cls (e.subst sid) ∧
      cls (flag τ) = cls m.flag := by
  obtain ⟨ep,found,σ,i,_,used,eq⟩ := path.command.origin valid R[21].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  have session : cls (σ src) = cls (e.subst sid) := (Option.some.inj (col 8)).trans path.session
  obtain ⟨core,dest⟩ := ackFields valid used e session
  obtain ⟨τ,j,peer,node,id,flagEq⟩ := targetAck valid used (core.symm ▸ quiet)
  exact ⟨τ,j,peer,node.trans dest,id.trans session,
    (Amf.tagParts (s := "NASC") (t := "NASC") (flagEq.trans (Option.some.inj (col 7)))).2.trans path.commandFlag⟩

private theorem freshNotPair {ex : Exe} {r i σ} (f : Execution.Fired T ex i r σ) (v : String) (x y : Seaf.M) :
    cls (σ (var v)) ≠ cls (pair x y) := by
  obtain ⟨n,value⟩ := f.sorted (var v)
  rw [value]
  exact TamarinDyLean.fresh_ne_constructor signatureOK n (f := "pair") (by decide +kernel) [x,y]
    (by change T.sig.hasSym "pair" 2 = true; decide +kernel)

/-- Authenticate the request received at the target. Its long form carries the
parent key and the branch flag and binds them to the source session. -/
theorem targetRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i R[19] σ) (quiet : ¬ ChannelRelease ex (cls (σ tran))) :
    ∃ (l : Mode), ∃ τ j, Execution.Fired T ex j l.forward τ ∧ cls (τ src) = cls (σ sid) ∧
      cls l.flag = cls (flag σ) ∧ cls (forwardParent l τ) = cls (nh σ) := by
  rcases recvOrigin valid used R[19].premises[2] (List.getElem_mem ..) rfl with ⟨ep,found,τ,j,made,args⟩|rev
  · change ep ∈ coreSends at found
    simp only [coreSends,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have raw := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[3]?) args)
    all_goals first
      | exact False.elim ((by decide : "ho_req_ack".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "ho_req_ack") (t := "ho_req") raw).1)
      | exact False.elim ((by decide : "ho_cmd".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "ho_cmd") (t := "ho_req") raw).1)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "MRU") (t := "ho_req") raw).1)
      | exact False.elim (pairNotPublic _ _ _ raw.symm)
      | skip
    all_goals have rest := pairParts (Amf.tagParts (s := "ho_req") (t := "ho_req") raw).2
    · exact (freshNotPair made "PDU_SESSION_ID" _ _ (pairParts rest.2).2).elim
    all_goals
      have tail := pairParts (pairParts rest.2).2
      first | refine ⟨.keep,τ,j,made,?_,?_,rest.1⟩ | refine ⟨.change,τ,j,made,?_,?_,rest.1⟩
      · exact (pairParts tail.2).2
      · exact (Amf.tagParts (s := "NASC") (t := "NASC") tail.1).2
  · exact (quiet rev).elim

end «5G_n2_handover».Amf
