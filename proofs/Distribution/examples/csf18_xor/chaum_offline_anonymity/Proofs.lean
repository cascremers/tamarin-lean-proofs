/-
  Design document §14 item 37 (D202): the lemma `coins` of
  `examples/csf18-xor/chaum_offline_anonymity.spthy` (Chaum's offline e-cash, with blind signatures
  as `[convergent]` equations and exclusive or; the bank is corrupted), proven with Bob DyLean's
  methodology, without hypotheses.

  The blinding `blind` gets the role `sencR` (`Labels.lean`, `TamarinDyLean/ProtocolProofs/BlindSig.lean`): as the
  builtin `senc(m, r)`, it is public, and its invariant asks that `m`'s label flows to the factor `r`'s
  and the encryption predicate of `r`, or a publishable `m` and `r`. A customer's factor `~r` is
  secret; its coin `~x` and the customers `~C` are public (the bank's key is revealed anyway). The
  encryption predicate of a factor `r = freshAt(t + 1)` says that `m` is publishable and that `C_1`
  logged `Mint(m, freshAt(t), r)`: the coin `~x` is the fresh value generated right before `~r`
  (D62). A `C_2` step receives the bank's signature of `blind(x, ~r)` for its stored `~y` and `~r`:
  the signature reveals `blind(x, ~r)`, whose factor is secret, so `Mint(x, ~y, ~r)` was logged.
-/
import Distribution.examples.csf18_xor.chaum_offline_anonymity.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset

open DY Tamarin
open Tamarin.Notation

namespace Chaum_Offline_Anonymity

namespace Coins

#tamarin_proof_traces roles [("blind", .sencR)]

#tamarin_disjointness

/-! ## Labels and predicates -/

/-- A factor `r = freshAt(t + 1)` blinds `m`: `m` is publishable, and `C_1` minted `m` with the coin
    `freshAt(t)` and `r`. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK r _ m tr := (m.label tr).CanFlow Label.pub tr.erase ∧
    ∃ t, r = freshAt (t + 1) ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.Mint m (freshAt t) r))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ hwm hle h
    obtain ⟨hl, t, hk, i, hi⟩ := h
    have hE := Trace.erase.mono _ _ hle
    refine ⟨?_, t, hk, i, actionAt_later hE hi⟩
    rw [← Bytes.label.mono _ _ _ hle hwm]
    exact Label.CanFlow.mono _ _ _ _ hE hl)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Bank_Ltk _ k => k.Publishable tr
    | .Bank_Pk _ p => ∃ k, p = node "pk" [k] ∧ k.Publishable tr
    | .Customer C => C.Publishable tr
    | .St_C_1 _ y r => ∃ t, y = freshAt t ∧ r = freshAt (t + 1) ∧ r.Invariant tr ∧ r.label tr = Label.secret
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Bank_Ltk _ k => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Bank_Pk _ p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, Bytes.Publishable.mono_fast _ _ _ hle hk⟩
    | Customer C => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | St_C_1 _ y r =>
      obtain ⟨t, hy, hr, hi, hl⟩ := h
      exact ⟨t, hy, hr, Bytes.Invariant.mono_fast _ _ _ hle hi,
        by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩

/-- `Coin(x, y, r)`: `C_1` minted `x` with `y` and `r` before. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Coin x y r => ∃ i, ActionAt tr.erase i (LAction.user (Action.Mint x y r))
    | _ => True

/-! ## The trace invariant, and the attacker-knowledge theorem with blind signatures -/

#combine +toplevel into Trace.Invariant, Trace.publishable_of_baseAttackerKnows from
  DY.Network, DY.Random,
  DY.PersistentGlobalState.State (Tamarin.LFact Fact),
  DY.ProtocolEvent (Tamarin.RuleInstance Action)

/-- Without the blind-signature and unblinding equations, the theory's equations are known to the
    label theory. -/
theorem sig_known : KnownEqs (sig.keep keepB) :=
  KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

instance : DHDrop := ⟨fun tr _ => dhDropAt_default (fun _ => rfl) tr⟩

instance : BPDrop := ⟨fun _ _ => Or.inl rfl⟩

/-- The signature predicate is `False`: unblinding has nothing to keep. -/
theorem blind_drop (tr : ProofTrace) (B : String) : BlindDropAt B tr := by
  intro k u m r h _
  exact h.elim

instance : DY.Bytes.publishable_of_attackerKnows.Part App.attackerKnows :=
  Tamarin.App.attackerPublishable_extra sig_known (fun tr _ B _ => blind_drop tr B)

#combine +toplevel into Bytes.publishable_of_attackerKnows from DY.Literal, DY.Random, App

/-! ## Terms -/

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hsign (m k : Bytes) : sign_u(m, k) = node "sign_u" [m, k] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hblind (m r : Bytes) : blind(m, r) = node "blind" [m, r] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem sign_role : AppRoles.role "sign_u" = some .recSig := by decide
theorem blind_role : AppRoles.role "blind" = some .sencR := by decide

/-- The attacker's applications keep publishability, on every trace. -/
theorem app_pub {tr : ProofTrace} (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false) : (Tamarin.app sig f args).Publishable tr :=
  app_publishable_extra sig_known (fun B _ => blind_drop _ B) f args h hpriv (.inl rfl) (.inl rfl)

theorem pub_pub {b : Bytes} {tr : ProofTrace} (hi : b.Invariant tr) (hl : b.label tr = Label.pub) :
    b.Publishable tr := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

theorem secret_not_pub {b : Bytes} {tr : ProofTrace} (hl : b.label tr = Label.secret) (hp : b.Publishable tr) :
    False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hl] at hc
  exact hc

theorem pair_mk {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (node "pair" [a, b]).Publishable tr := by
  refine node_publishable ?_ (.inl (by decide))
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- A blinding of a minted, publishable `m` by a secret factor `r = freshAt(t + 1)` is publishable. -/
theorem blind_pub {m r y : Bytes} {t : Nat} {tr : ProofTrace} (hm : m.Publishable tr) (hr : r.Invariant tr)
    (hrl : r.label tr = Label.secret) (hrt : r = freshAt (t + 1)) (hy : y = freshAt t) {i : Nat}
    (hi : ActionAt tr.erase i (LAction.user (Action.Mint m y r))) :
    (node "blind" [m, r]).Publishable tr := by
  have hsh : shape "blind" [m, r] = .senc m r := by rw [shape_role blind_role (by decide)]; rfl
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hm.1
    · exact hr
  · rw [hsh]
    simp only [invExtra]
    refine .inl ⟨?_, hm.2, t, hrt, i, hy ▸ hi⟩
    rw [hrl]
    intro E _ hc
    exact (Label.not_isCorrupt_secret _ hc).elim
  · rw [node_label]
    have : labelRule tr "blind" [m, r] (·.label tr) = Label.pub := by
      unfold labelRule
      rw [hsh]
      simp [destructors]
      rfl
    rw [this]
    exact Label.canFlow_refl _ _

/-- A signature under a publishable key of a publishable message is publishable. -/
theorem sign_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Publishable tr) :
    (node "sign_u" [m, k]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hm.1
    · exact hk.1
  · rw [shape_role sign_role (by decide)]
    simp only [roleShape, invExtra]
    exact .inr hk
  · rw [node_label, labelRule_recSig sign_role (by decide)]; exact hm.2

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInvF Register_Corrupted_Bank_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Register_Corrupted_Bank_pk, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hk : (Register_Corrupted_Bank_pk.ltkB fr).Publishable tr' := pub_pub h0.1 h0.2.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_Corrupted_Bank_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · exact ⟨_, hpk _, hk⟩
  · intro o ho
    simp only [Register_Corrupted_Bank_pk, List.mem_singleton] at ho
    subst ho
    exact hk⟩

theorem agent_ok : RuleInvF regular_agent (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, regular_agent, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hC : (regular_agent.C fr).Publishable tr' := pub_pub h0.1 h0.2.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [regular_agent, List.mem_singleton] at hc
    subst hc
    exact hC
  · intro o ho
    simp only [regular_agent, List.mem_singleton] at ho
    subst ho
    exact hC⟩

theorem subject_ok : RuleInvF test_subject (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, test_subject, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [test_subject]⟩
  intro c hc
  simp only [test_subject, List.mem_singleton] at hc
  subst hc
  exact pub_pub h0.1 h0.2.1⟩

/-- `C_1`'s coin `~x` is public, its factor `~r` secret. -/
def c1Labels : Nat → (Bytes → Label) × Usage
  | 0 => (fun _ => Label.pub, Usage.nothing)
  | _ => (fun _ => Label.secret, Usage.nothing)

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
  have hxor : (xor(C_1.x fr, σ.C)).Publishable tr' := app_pub "xor" _ (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hC') (.inl (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_1, List.mem_singleton] at hc
    subst hc
    exact ⟨_, hx0, hr1, h1'.1, h1'.2⟩
  · intro o ho
    simp only [C_1, List.mem_singleton] at ho
    subst ho
    rw [hpair, hblind, hblind]
    have hm1 := actionAt_of_loggedAt hlog (a := Action.Mint xor(C_1.x fr, σ.C) (C_1.x fr) (C_1.r fr)) (by simp [C_1])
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
    rw [hpair, show C_2.s σ fr = node "sign_u" [σ.x, σ.skB] from hsign _ _]
    have hx' := Bytes.Publishable.mono_fast _ _ _ hle hx
    exact pair_mk hx' (sign_pub hx' (Bytes.Publishable.mono_fast _ _ _ hle hk))⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, agent_ok⟩
  · exact ⟨_, subject_ok⟩
  · exact ⟨_, c1_ok⟩
  · exact ⟨_, c2_ok.toF⟩

/-- **`coins`**: every spent coin was minted, with its blinding factor. -/
theorem coins_proof : coins := by
  intro tr h hlin hres x y r i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨j, hj⟩ : ∃ j, ActionAt (trP.prefix i).erase j (LAction.user (Action.Mint x y r)) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hj
  exact ⟨j, (actionAt_prefix hj).2⟩

end Coins

end Chaum_Offline_Anonymity
