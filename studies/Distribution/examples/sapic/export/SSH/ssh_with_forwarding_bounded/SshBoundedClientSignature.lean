import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.SshBoundedRequests

namespace SSH.Bounded.Channel
open Tamarin.Semantics ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Authenticated (σ : GS) := verifies (Q (V σ "sig2.2")) (Q (pair (V σ "nestlvl.1") (digestS σ))) (Q (pk (σ pVar)))

theorem forwardedShare {ex i σ} (n : Nat) (member : n ∈ [40,44,48,52,56]) (valid : Valid ex)
    (fire : Fire ex i (ruleAt n) σ) (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (sorts : θ.RespectsSorts deep.sig) (k a b : M) (digest : Q (V σ "ms.1") = Q (transcript k a b)) : Live ex (Q a) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain ⟨j,τ,_,made,equal⟩ := earlierState valid fire 37 56 [msg "ms.1"] [Q (V σ "ms.1")] (arg0 n)
    (by rcases member with rfl|rfl|rfl|rfl|rfl <;> exact .head _) (by decide +kernel)
    (by rcases member with rfl|rfl|rfl|rfl|rfl <;> rfl)
  have carried : Q (V τ "ms.1") = Q (V σ "ms.1") := (List.cons.inj (Option.some.inj equal)).1
  exact requestShare false valid made adm θ sorts k a b (carried.trans digest)

theorem signedShare {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 80) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (checked : Authenticated σ) : Live ex (Q (V σ "A.2")) := by
  let m := pair (V σ "nestlvl.1") (digestS σ)
  let k := pk (σ pVar)
  let g := signingGuard (guard (Q m) (Q k))
  obtain ⟨x,y,sig,data,key⟩ := checked
  have good : g [Q x,Q y] = true := by
    change decide (Q x = Q m ∧ MsgE.applySym "pk" [Q y] = Q k) = true
    exact decide_eq_true ⟨data.symm,(Msg.cls_app (E := E) "pk" [y]).symm.trans key.symm⟩
  have dirty := dirtyVariable (symbol := signer) (guard := g) (σ := σ) (p := arg0 80)
    (t := (arg0 80).args.getD 0 (.pub "")) (v := msg "sig2.2") (args := [x,y])
    (constructorOK _ (.inl rfl) _) signatureCols (by decide +kernel) (by decide +kernel) sig good
  have issued := issuedKey valid fire pVar 8 (.inr ⟨rfl,rfl⟩) (arg0 80) (.head _) (Q (σ pVar)) rfl
  obtain ⟨ep,found,τ,j,lt,made,hit⟩ := earlier signer _ _ signatureCols valid fire (arg0 80) (.head _) dirty
  let entry (n : Nat) := (ruleAt n,Site.application (sigArgs n))
  change ep ∈ [entry 31,entry 40,entry 44,entry 48,entry 52,entry 56,entry 67,entry 153] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have fields := hitArgs (σ := τ) (m := Q m) (k := Q k) hit
  · have eq : Q (digestP false τ) = Q (digestS σ) := (pairParts fields.1).2
    exact (transcriptFields eq).2.1 ▸ liveSlot valid made _ 15 (.inl ⟨rfl,rfl⟩) (arg0 31) (.head _) rfl
  · exact forwardedShare 40 (by decide) valid made adm θ sorts _ _ _ (pairParts fields.1).2
  · exact forwardedShare 44 (by decide) valid made adm θ sorts _ _ _ (pairParts fields.1).2
  · exact forwardedShare 48 (by decide) valid made adm θ sorts _ _ _ (pairParts fields.1).2
  · exact forwardedShare 52 (by decide) valid made adm θ sorts _ _ _ (pairParts fields.1).2
  · exact forwardedShare 56 (by decide) valid made adm θ sorts _ _ _ (pairParts fields.1).2
  · have distinct : Q (τ sVar) = Q (σ pVar) := pkInjective fields.2
    exact (differentRoles valid (distinct ▸ issuedKey valid made sVar 4 (.inl ⟨rfl,rfl⟩) (arg0 67) (.head _) (Q (τ sVar)) rfl) issued).elim
  · have same : Q (V τ "x2") = Q (σ pVar) := pkInjective fields.2
    apply False.elim
    apply signingKeyHidden valid 8 pVar (.inr ⟨rfl,rfl⟩) issued made ((ruleAt 153).premises.getD 1 noFact) (.tail _ (.head _))
    change (⟨"K",true,[Q (V τ "x2")]⟩ : GFact FV PV E) = _
    rw [same]

end
end SSH.Bounded.Channel
