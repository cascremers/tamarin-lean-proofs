import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.SshBoundedClientSignature

namespace SSH.Bounded.Channel
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

@[ext] structure Session where
  a : C
  b : C
  server : C
  client : C
  level : C
  signature : C

abbrev session (a b k p l s : M) : Session := ⟨Q a,Q b,Q k,Q p,Q l,Q s⟩
abbrev serverSession (σ : GS) := session (V σ "A.2") (share (F σ "b.1")) (pk (σ sVar)) (pk (σ pVar))
  (V σ "nestlvl.1") (V σ "sig2.2")
abbrev remoteSession (σ : GS) := session (share (F σ "aR.1")) (V σ "B.3") (pk (σ sVar)) (V σ "pkP.1")
  (V σ "lvlf.1") (V σ "sig2.3")
abbrev clientLevel (remote : Bool) (σ : GS) := if remote then V σ "lvlf.1" else lit "source"
abbrev clientPub (remote : Bool) (σ : GS) := if remote then V σ "pkP.1" else pk (σ pVar)
abbrev peerSession (remote : Bool) (σ : GS) := session (share (F σ (ephemeral remote))) (V σ (peer remote))
  (pk (σ sVar)) (clientPub remote σ) (clientLevel remote σ)
  (if remote then V σ "sig2.3" else signatureOf (pair (lit "source") (digestP false σ)) (σ pVar))

abbrev Session.event (s : Session) := row "AcceptP2" [s.a,s.b,s.server,s.client,s.level]
abbrev Session.auth (s : Session) := verifies s.signature
  (MsgE.applySym "pair" [s.level,MsgE.applySym "hash" [MsgE.applySym "pair" [s.server,MsgE.applySym "pair" [s.a,s.b]]]]) s.client
theorem authGround (a b k p l s : M) : (session a b k p l s).auth ↔ verifies (Q s) (Q (pair l (transcript k a b))) (Q p) := by
  simp only [Session.auth,session,transcript,hash,pair,Msg.cls_app,List.map_cons,List.map_nil]

abbrev WasAccepted (ex : Exe) (i : Nat) (s : Session) := ∃ j, j < i ∧ ex.trace.actionOccursAt s.event (tick j)
abbrev checkedNo (remote : Bool) := if remote then 115 else 82
abbrev checkedSession (remote : Bool) (σ : GS) := if remote then remoteSession σ else serverSession σ

theorem sessionChecked {ex i σ} (remote : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (checkedNo remote)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    (checkedSession remote σ).auth := by
  let event := act0 (checkedNo remote)
  let term (j : Nat) := event.args.getD j (.pub "")
  have built (j : Nat) (hj : j < 2) : ((term j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => cases remote <;> decide +kernel
  have seen := (fire.firingAt valid).action event (by cases remote <;> exact .head _)
  have eq := adm.2 deep.restrictions[0] (.head _) θ sorts (tick i) _ (built 0 (by decide)) _ (built 1 (by decide))
  cases remote <;> apply (authGround ..).2 <;> apply verified <;> exact Msg.cls_eq_iff.mpr (eq seen)

abbrev vars (remote : Bool) : List Var := if remote then
  [scalar "aR.1",msg "B.3",sVar,msg "pkP.1",msg "lvlf.1",msg "sig2.3"] else
  [msg "A.2",scalar "b.1",sVar,pVar,msg "nestlvl.1",msg "sig2.2"]

/-- Transport the six session fields along the local state of the emitting
party. The projected fields also include the signature verified on this path. -/
theorem sessionBefore {ex i σ} (remote : Bool) (start stop : Nat)
    (route : (remote = true ∧ start = 115 ∧ stop = 118) ∨ (remote = false ∧
        ((start = 80 ∧ stop = 84) ∨ (start = 82 ∧ stop = 84))))
    (valid : Valid ex) (fire : Fire ex i (ruleAt stop) σ) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt start) τ ∧ checkedSession remote τ = checkedSession remote σ := by
  let values := (vars remote).map (fun v => Q (σ v))
  obtain ⟨j,τ,lt,made,equal⟩ := earlierState valid fire start stop (vars remote) values (arg0 stop)
    (by rcases route with ⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> exact .head _)
    (by rcases route with ⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> decide +kernel)
    (by rcases route with ⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rfl)
  refine ⟨j,τ,lt,made,?_⟩
  have same : (vars remote).map (fun v => Q (τ v)) = values := by
    rcases route with ⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> exact Option.some.inj equal
  cases remote <;>
    simp only [values,vars,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.map_nil,List.cons.injEq,and_true] at same
  · obtain ⟨a,b,k,p,l,s⟩ := same
    exact Session.ext a (shareCong b) (pkCong k) (pkCong p) l s
  · obtain ⟨a,b,k,p,l,s⟩ := same
    exact Session.ext (shareCong a) b (pkCong k) p l s

theorem sendAccepted {ex i σ} (remote : Bool) (valid : Valid ex)
    (fire : Fire ex i (ruleAt (if remote then 118 else 31)) σ) : WasAccepted ex i (peerSession remote σ) := by
  let n := if remote then 118 else 31
  let prev := if remote then 117 else 30
  obtain ⟨ep,found,τ,j,lt,made,same⟩ := fire.origin valid (arg0 n) (by cases remote <;> exact .head _)
  have unique : deep.producers (arg0 n).name = [(ruleAt prev,conc0 prev)] := by cases remote <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  have ev := (made.firingAt valid).action (act0 prev) (by cases remote <;> exact .head _)
  have fields : (act0 prev).inst E τ = (peerSession remote σ).event := by
    cases remote
    · have a := shareCong (show Q (F τ "a.1") = Q (F σ "a.1") from congrArg (field 0) same)
      have b : Q (V τ "B.1") = Q (V σ "B.1") := congrArg (field 4) same
      have k := pkCong (show Q (τ sVar) = Q (σ sVar) from congrArg (field 3) same)
      have p := pkCong (show Q (τ pVar) = Q (σ pVar) from congrArg (field 2) same)
      change (peerSession false τ).event = (peerSession false σ).event
      change row "AcceptP2" [Q (share (F τ "a.1")),Q (V τ "B.1"),Q (pk (τ sVar)),Q (pk (τ pVar)),Q (lit "source")] = _
      rw [a,b,k,p] <;> rfl
    · have a := shareCong (show Q (F τ "aR.1") = Q (F σ "aR.1") from congrArg (field 0) same)
      have b : Q (V τ "B.3") = Q (V σ "B.3") := congrArg (field 11) same
      have k := pkCong (show Q (τ sVar) = Q (σ sVar) from congrArg (field 4) same)
      have p : Q (V τ "pkP.1") = Q (V σ "pkP.1") := congrArg (field 7) same
      have l : Q (V τ "lvlf.1") = Q (V σ "lvlf.1") := congrArg (field 6) same
      change row "AcceptP2" [Q (share (F τ "aR.1")),Q (V τ "B.3"),Q (pk (τ sVar)),Q (V τ "pkP.1"),Q (V τ "lvlf.1")] = _
      rw [a,b,k,p,l] <;> rfl
  exact ⟨j,lt,fields ▸ ev⟩

end
end SSH.Bounded.Channel
