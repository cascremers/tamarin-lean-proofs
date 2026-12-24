import External.imessage_pq3.model.SignedPackets

namespace iMessagePQ3.AuthenticatedPacket
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews SignedPackets
open SessionEvents (T R Q row)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem ok : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem tagMismatch (k : Receive) (σ : GSubst FV PV) {ρ : GSubst FV PV} {m : TheoryTerm}
    (tag : TupleTags.rawField (path 0) m = some (.pub "nf_reg")) : cls (m.inst ρ) ≠ cls (k.body.inst σ) := by
  intro eq
  have sent := TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) ρ _ _ _ tag
  have got := TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ (path 0) k.body
    (.pub "msg_sig") (by cases k <;> rfl)
  have different := sent.symm.trans ((congrArg (TupleTags.field (path 0)) eq).trans got)
  have same := ok.respects TamarinDyLean.inj_id different
  change TamarinDyLean.vl T.sig id (lit "nf_reg") = TamarinDyLean.vl T.sig id (lit "msg_sig") at same
  simp only [lit,TamarinDyLean.vl_pub] at same
  exact (by decide : "nf_reg".toUTF8 ≠ "msg_sig".toUTF8) (TamarinDyLean.pvOf_inj same)

/-- A receiving rule before identity-key disclosure authenticates the complete
signed body of a preceding send, including both endpoint names and the message
key indicator. -/
theorem fromSend {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (k : Receive) (fire : Execution.Fired T ex i k.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    ∃ s : Send, ∃ ρ u, u < i ∧ Execution.Fired T ex u s.rule ρ ∧ cls (s.body.inst ρ) = cls (k.body.inst σ) := by
  classical
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := SignatureOrigin.origin valid fire k.input (by cases k <;> decide +kernel)
    (k.input.args[0]'(by cases k <;> decide)) (by cases k <;> exact List.mem_singleton_self _)
    (by cases k <;> exact of_decide_eq_true rfl) (verified adm valid k fire)
  let sites := SignatureOrigin.origins
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (tagMismatch k σ rfl (SignatureOrigin.matched hit).1)
  · exact False.elim (tagMismatch k σ rfl (SignatureOrigin.matched hit).1)
  · exact ⟨.start,ρ,u,lt,step,(SignatureOrigin.matched hit).1⟩
  · exact ⟨.symmetric,ρ,u,lt,step,(SignatureOrigin.matched hit).1⟩
  · exact ⟨.withKem,ρ,u,lt,step,(SignatureOrigin.matched hit).1⟩
  · exact ⟨.withoutKem,ρ,u,lt,step,(SignatureOrigin.matched hit).1⟩
  · obtain ⟨ν,j,registered,who,identity⟩ := peer valid k fire
    obtain ⟨n,value⟩ := (show ∃ n, fr ν "idKey" = .fresh n from registered.sorted ⟨"idKey",.fresh⟩)
    have pre := (fire.firingAt valid).action (k.rule.actions[0]'(by cases k <;> decide)) (List.getElem_mem ..)
    have prePQ : ex.trace.actionOccursAt (row "PrePQAttack" []) ((i+1 : Nat) : Rat) := by cases k <;> exact pre
    have unknown := IdentityKeys.hidden adm valid registered value prePQ (who.symm ▸ quiet) step lt
    have signedKey : cls (pk (msg ρ "x2")) = cls (pk (fr ν "idKey")) :=
      (SignatureOrigin.matched hit).2.trans identity.symm
    exact False.elim (unknown (TamarinDyLean.free_application_argument ok (f := "pk")
      (xs := [msg ρ "x2"]) (ys := [fr ν "idKey"]) (by decide) (by decide : T.sig.hasSym "pk" 1 = true) (by decide : T.sig.hasSym "pk" 1 = true)
      signedKey 0 rfl rfl (step.sorted ⟨"x2",.msg⟩) (T.built_term ok.natsyms registered.sorted (.var ⟨"idKey",.fresh⟩) (by decide))))

end iMessagePQ3.AuthenticatedPacket
