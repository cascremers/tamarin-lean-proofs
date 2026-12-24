import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingPackets

namespace SSH.Forwarding.Channel
open Tamarin.Semantics ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def sigArgs (n : Nat) : List TheoryTerm :=
  ((obligations signer signatureCols [ruleAt n]).filterMap (fun (_,s) => match s with
    | .application xs => some xs | _ => none)).getD 0 []

theorem differentRoles {ex q} (valid : Valid ex) (srv : Issued ex 4 sVar q) (cli : Issued ex 9 pVar q) : False := by
  obtain ⟨i,σ,f,h⟩ := srv
  obtain ⟨j,τ,g,e⟩ := cli
  have wrong := f.allocationConclusionNames g valid (by decide +kernel) (x := .var sVar) (y := .var pVar)
    (.tail _ (.head _)) (.tail _ (.head _)) (h.trans e.symm)
  exact (by decide : ["State_111"] ≠ ["State_1111111"]) wrong

abbrev Authenticated (σ : GS) := verifies (Q (V σ "sig2.2")) (Q (pair (V σ "nestlvl.1") (digestS σ))) (Q (pk (σ pVar)))

theorem signedShare {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 59) σ) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (checked : Authenticated σ) : Live ex (Q (V σ "A.2")) := by
  obtain ⟨x,y,sig,data,key⟩ := checked
  let g := exactArgs [Q x,Q y]
  have dirty := dirtyVariable (symbol := signer) (guard := g) (σ := σ) (p := arg0 59)
    (t := (arg0 59).args.getD 0 (.pub "")) (v := msg "sig2.2") (args := [x,y])
    (constructorOK _ (.inl rfl) _) signatureCols (by decide +kernel) (by decide +kernel) sig (decide_eq_true rfl)
  have issued := issuedKey valid fire pVar 9 (.inr ⟨rfl,rfl⟩) (arg0 59) (.head _) (Q (σ pVar)) rfl
  obtain ⟨ep,found,τ,j,lt,made,hit⟩ := earlier signer _ _ signatureCols valid fire (arg0 59) (.head _) dirty
  let entry (n : Nat) := (ruleAt n,Site.application (sigArgs n))
  change ep ∈ [entry 32,entry 40,entry 50,entry 116] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl
  all_goals have fields := arguments_of_hit hit
  · have eq := (List.cons.inj fields).1.trans data.symm
    have d : Q (digestP false τ) = Q (digestS σ) := (pairParts eq).2
    exact (transcriptFields d).2.1 ▸ liveSlot valid made _ 17 (.inl ⟨rfl,rfl⟩) (arg0 32) (.head _) rfl
  · have eq := (List.cons.inj fields).1.trans data.symm
    have d : Q (V τ "ms.1") = Q (digestS σ) := (pairParts eq).2
    obtain ⟨u,χ,_,received,equal⟩ := earlierState valid made 38 40 [msg "ms.1"] [Q (V τ "ms.1")] (arg0 40)
      (.head _) (by decide +kernel) rfl
    have carried : Q (V χ "ms.1") = Q (V τ "ms.1") := (List.cons.inj (Option.some.inj equal)).1
    exact requestShare valid received adm θ sorts _ _ _ (carried.trans d)
  · have equal : Q (τ sVar) = Q (σ pVar) := (List.cons.inj (List.cons.inj fields).2).1.trans (pkInjective key).symm
    exact (differentRoles valid (equal ▸ issuedKey valid made sVar 4 (.inl ⟨rfl,rfl⟩) (arg0 50) (.head _) (Q (τ sVar)) rfl) issued).elim
  · have equal : Q (V τ "x2") = Q (σ pVar) := (List.cons.inj (List.cons.inj fields).2).1.trans (pkInjective key).symm
    apply False.elim
    apply signingKeyHidden valid 9 pVar (.inr ⟨rfl,rfl⟩) issued made ((ruleAt 116).premises.getD 1 noFact) (.tail _ (.head _))
    change (⟨"K",true,[Q (V τ "x2")]⟩ : GFact FV PV E) = _
    rw [equal]

end
end SSH.Forwarding.Channel
