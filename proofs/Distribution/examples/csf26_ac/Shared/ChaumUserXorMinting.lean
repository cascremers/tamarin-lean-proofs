import Distribution.Shared.ChaumMintingCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.SemanticsIff

import TamarinDyLean.ProtocolProofs.ACLabels
import TamarinDyLean.ProtocolProofs.ACXorNormal

#tamarin_proof_fixture
set_option tamarin.corpusLemmas false
run_cmd ChaumMintingCommands.model ChaumMintingInputs.userXorSource "ChaumUserXorWitness"

run_cmd ChaumMintingCommands.declarations "ChaumUserXorWitness" "open DY Tamarin\n" "/-- Without the blind-signature"

/-- Without the blind-signature and unblinding equations, the theory's equations are known to the
    label theory. -/
theorem sig_known : KnownEqs (sig.noAC.keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

run_cmd ChaumMintingCommands.declarations "ChaumUserXorWitness" "instance : DHDrop" "instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows"

/-- Blinding and public exclusive-or operations preserve the minting invariant. -/
theorem app_pub {tr : ProofTrace} (f : String) (args : List Bytes)
    (h : ∀ a ∈ args, a.Publishable tr) (hpriv : f ∈ reserved ∨ AppRoles.priv f = false) :
    (Tamarin.app sig f args).Publishable tr := by
  by_cases hf : f = "xorr"
  · subst f
    rw [app_xorU rfl rfl rfl rfl (by decide), ← mkAC_xorr]
    apply mkAC_publishable (by decide) (by decide) (by decide) _ h
    intro e eq
    obtain rfl : e = "zeroo" := (Option.some.inj eq).symm
    decide
  · have off : sig.acSym? f = none := by
      change ([xorrSym].find? (fun ac => ac.name == f)) = none
      simp [xorrSym]
      exact Ne.symm hf
    rw [app_noAC off]
    exact app_publishable_extra sig_known (fun B _ => blind_drop _ B) f args h hpriv (.inl rfl) (.inl rfl)

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows where
  pf := by
    intro b tr _ hp
    rcases hp with ⟨f, args, hf, rfl, hargs⟩ | ⟨off, _⟩ | ⟨s, hs, elem, _⟩
    · exact app_pub f args hargs (.inr (sig_known.priv_of_public
        (Tamarin.Semantics.Signature.isPublic_of_canApply (sig := sig.noAC.keep keepB) hf)))
    · contradiction
    · change s ∈ [xorrSym] at hs
      obtain rfl := List.mem_singleton.mp hs
      contradiction

run_cmd ChaumMintingCommands.declarations "ChaumUserXorWitness" "#combine +toplevel into Bytes.publishable_of_attackerKnows" "/-- The attacker's applications keep publishability"

run_cmd ChaumMintingCommands.declarations "ChaumUserXorWitness" "theorem pub_pub" "theorem c1_ok"

theorem c1_ok : RuleInvF C_1 (fun _ i => c1Labels i) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hC := hprems (Prem.persistent (LFact.user (Fact.Customer σ.C))) (by simp [C_1])
  simp only [Prem.fact, stateInv_user] at hC
  have hC : σ.C.Publishable tr := hC
  refine ⟨by simp [eventInv_mkInstance, C_1, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have h0' : (C_1.x fr).Invariant tr' ∧ (C_1.x fr).label tr' = Label.pub := ⟨h0.1, h0.2.1⟩
  have h1' : (C_1.r fr).Invariant tr' ∧ (C_1.r fr).label tr' = Label.secret := ⟨h1.1, h1.2.1⟩
  have hx0 : C_1.x fr = freshAt (tr.length - C_1.nFresh) := (hfresh 0 (by decide)).2
  have hr1 : C_1.r fr = freshAt (tr.length - C_1.nFresh + 1) := (hfresh 1 (by decide)).2
  have hx : (C_1.x fr).Publishable tr' := pub_pub h0'.1 h0'.2
  have hC' := Bytes.Publishable.mono_fast _ _ _ hle hC
  have hxor : (xorr(σ.C, C_1.x fr)).Publishable tr' := app_pub "xorr" _ (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hC'
    · exact hx) (.inr (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_1, List.mem_singleton] at hc
    subst hc
    exact ⟨_, hx0, hr1, h1'.1, h1'.2⟩
  · intro o ho
    simp only [C_1, List.mem_singleton] at ho
    subst ho
    rw [hpair, hblind, hblind]
    have hm1 := actionAt_of_loggedAt hlog (a := Action.Mint xorr(σ.C, C_1.x fr) (C_1.x fr) (C_1.r fr)) (by simp [C_1])
    have hm2 := actionAt_of_loggedAt hlog (a := Action.Mint (C_1.x fr) (C_1.x fr) (C_1.r fr)) (by simp [C_1])
    exact pair_mk (blind_pub hxor h1'.1 h1'.2 hr1 hx0 hm1) (blind_pub hx h1'.1 h1'.2 hr1 hx0 hm2)⟩

theorem c2_ok : RuleInv C_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hst := hprems (Prem.persistent (LFact.user (Fact.St_C_1 σ.C σ.y σ.r))) (by simp [C_2])
  simp only [Prem.fact, stateInv_user] at hst
  obtain ⟨t, hy, hr, hri, hrl⟩ : ∃ t, σ.y = freshAt t ∧ σ.r = freshAt (t + 1) ∧ σ.r.Invariant tr ∧
      σ.r.label tr = Label.secret := hst
  have hin := hprems (Prem.linear (LFact.In sign_u(blind(σ.x, σ.r), σ.skB))) (by simp [C_2])
  simp only [Prem.fact, stateInv_In, hsign, hblind] at hin
  have hpb := hprems (Prem.persistent (LFact.user (Fact.Bank_Pk σ.B pk(σ.skB)))) (by simp [C_2])
  simp only [Prem.fact, stateInv_user] at hpb
  obtain ⟨k, hpk', hk⟩ : ∃ k, pk(σ.skB) = node "pk" [k] ∧ k.Publishable tr := hpb
  rw [hpk] at hpk'
  obtain ⟨-, hkk⟩ := node_inj hpk'
  simp only [List.cons.injEq, and_true] at hkk
  subst hkk
  -- the signature reveals `blind(x, r)`, whose factor `r` is secret
  have hi := hin.1
  rw [node_Invariant] at hi
  have hbi := hi.1 (node "blind" [σ.x, σ.r]) (by simp)
  have hbi' := hbi
  rw [node_Invariant, shape_role blind_role (by decide)] at hbi'
  have hxi := hbi'.1 σ.x (by simp)
  have h2 := hbi'.2
  simp only [roleShape, invExtra] at h2
  obtain ⟨hxl, t', hrt', i, hmint⟩ : (σ.x.label tr).CanFlow Label.pub tr.erase ∧
      ∃ t', σ.r = freshAt (t' + 1) ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.Mint σ.x (freshAt t') σ.r)) := by
    rcases h2 with ⟨-, hp⟩ | ⟨-, hrp⟩
    · exact hp
    · exact (secret_not_pub hrl hrp).elim
  have htt : t' = t := by
    have := freshAt_inj (hrt'.symm.trans hr)
    omega
  subst htt
  rw [← hy] at hmint
  have hx : σ.x.Publishable tr := ⟨hxi, hxl⟩
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [C_2], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [C_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨i, hmint⟩
    · trivial
  · intro o ho
    simp only [C_2, List.mem_singleton] at ho
    subst ho
    rw [hpair, hsign]
    have hx' := Bytes.Publishable.mono_fast _ _ _ hle hx
    exact pair_mk hx' (sign_pub hx' (Bytes.Publishable.mono_fast _ _ _ hle hk))⟩

run_cmd ChaumMintingCommands.declarations "ChaumUserXorWitness" "theorem rules_ok" "end Chaum_Offline_Anonymity"

end ChaumUserXorWitness

namespace ChaumUserXorWitness
#tamarin_semantics_iff

theorem minted_coins : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep coins.deep :=
  coins.semantics_iff.2 Coins.coins_proof

end ChaumUserXorWitness
