import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingPublic

namespace SSH.Forwarding.Channel
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev ephemeral (remote : Bool) := if remote then "aR.1" else "a.1"
abbrev peer (remote : Bool) := if remote then "B.3" else "B.1"
abbrev digestS (σ : GS) := transcript (pk (σ sVar)) (V σ "A.2") (share (F σ "b.1"))
abbrev digestP (remote : Bool) (σ : GS) := transcript (pk (σ sVar)) (share (F σ (ephemeral remote))) (V σ (peer remote))
abbrev clientKey (dir : FunctionSymbolName) (remote : Bool) (σ : GS) :=
  derive dir (powerOf (V σ (peer remote)) (F σ (ephemeral remote))) (digestP remote σ)
abbrev serverKey (σ : GS) := pKey (powerOf (V σ "A.2") (F σ "b.1")) (digestS σ)

abbrev EphemeralSlot (n : Nat) (v : Var) :=
  (n = 17 ∧ v = scalar "a.1") ∨ (n = 46 ∧ v = scalar "b.1") ∨ (n = 75 ∧ v = scalar "aR.1")

theorem liveSlot {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var) (n : Nat)
    (which : EphemeralSlot n v) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (held : holdsKey v (p.inst E σ) (Q (σ v))) : Live ex (Q (share (σ v))) := by
  have check : rules.all (StateProvenance.check (keyViews v) (origins n)) = true := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨ep,found,τ,j,_,made,same⟩ := StateProvenance.originIn (T := deep) (keyViews v) (origins n) check valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  have eq : Q (τ v) = Q (σ v) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (List.cons.inj (Option.some.inj same)).1
  obtain ⟨k,value,chosen⟩ := allocation valid made v
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .tail _ (.head _))
  refine ⟨k,?_,shareCong (eq.symm.trans (congrArg Q value))⟩
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact chosen

/-- The existing one-forwarding server-authentication theorem supplies the
responder's allocation on the trace on which the source client accepts. -/
theorem livePeer {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 24) σ) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) : Live ex (Q (V σ "B.1")) := by
  let term (j : Nat) := (act0 24).args.getD j (.pub "")
  have built (j : Nat) (hj : j < 5) : ((term j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ => decide +kernel
  have seen := (fire.firingAt valid).action (act0 24) (.head _)
  have prior := SSH.injPS.holds ex.trace adm θ sorts _ (built 0 (by decide)) _ (built 1 (by decide))
    _ (built 2 (by decide)) _ (built 3 (by decide)) _ (built 4 (by decide)) (tick i) seen
  obtain ⟨p,_,u,_,ev⟩ := prior
  obtain ⟨ep,found,τ,j,made,_,same⟩ := Execution.fired_of_action (T := deep) valid ev
  change ep ∈ [(ruleAt 48,act0 48)] at found
  obtain rfl := List.mem_singleton.mp found
  have b : Q (share (F τ "b.1")) = Q (V σ "B.1") := congrArg (field 1) same
  exact b ▸ liveSlot valid made (scalar "b.1") 46 (.inr (.inl ⟨rfl,rfl⟩)) (arg0 48) (.head _) rfl

theorem protectedRequest {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 38) σ) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) : markedKey ex (Q (clientKey "kdfStoP" false σ)) = true := by
  obtain ⟨j,τ,_,made,equal⟩ := earlierState valid fire 24 38 [msg "B.1"] [Q (V σ "B.1")]
    (arg0 38) (.head _) (by decide +kernel) rfl
  have b : Q (V τ "B.1") = Q (V σ "B.1") := (List.cons.inj (Option.some.inj equal)).1
  have own := liveSlot valid fire (scalar "a.1") 17 (.inl ⟨rfl,rfl⟩) (arg0 38) (.head _) rfl
  exact shared (b ▸ livePeer valid made adm θ sorts) own

end
end SSH.Forwarding.Channel
