/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy` without its sources lemma.
  Tamarin does not decide `Unbind_PCR_charn`, `exclusive_secrets` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): `Unbind_PCR_charn` and `exclusive_secrets` of
  `examples/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy`, without hypotheses.

  `Unbind_PCR_charn`: a stored `PCR(x)` comes from `PCR_Init` (which logs `PCR_Init(x, aik)`), from
  `PCR_Extend` (which logs `PCR_Extend(xPrev, y, x)`), or from `PCR_Unbind`, which reads `PCR(x)`
  first (induction on positions).

  `exclusive_secrets`, with Bob DyLean's methodology: the attestation identity key and the key-table
  keys are secret; a certificate names a key-table key whose usage names its PCR value
  `h('pcr0', $a)`. Alice's secrets are corrupt once the TPM unbinds them, and their usages name the
  PCR values of the keys she encrypted them under. A secret the attacker knows was unbound; at its
  first unbinding the ciphertext was Alice's (otherwise the secret was known, so unbound, earlier),
  so the TPM's PCR value was the one Alice's key names. The PCR facts form one chain (`PCR_Init`
  happens once, `UniqueInit_unique`; each PCR fact is consumed once; `chain_order`), along which
  each value extends the earlier ones; two values `h('pcr0', b0)` and `h('pcr0', b1)` on it are
  equal, but Alice checked that the two PCR values differ (`Ineq_checks_succeed`).
-/
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace TPM_Exclusive_Secrets

#tamarin_proof_traces

#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

/-- **Every stored PCR value was initialised or extended.** -/
theorem pcr_origin (hes : ReachableE rules es) : ∀ t : Nat, ∀ {x : Bytes},
    es[t]? = some (.st (.user (Fact.PCR x))) →
    (∃ aik j, ActionAt (build es) j (LAction.user (Action.PCR_Init x aik))) ∨
      ∃ y xPrev j, ActionAt (build es) j (LAction.user (Action.PCR_Extend xPrev y x)) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro x ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CreateKey, PCR_CertKey, PCR_Unbind, Alice_Init] at hm; done)
  · simp only [PCR_Init, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq, reduceCtorEq] at hm
    refine .inl ⟨(freshVec pre.length PCR_Init.nFresh)[0]'(by simp [PCR_Init]), _, act_of_step hstep ?_⟩
    simp [PCR_Init, hm]
  · simp only [PCR_Extend, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq] at hm
    exact .inr ⟨σ.y, σ.x, _, act_of_step hstep (by simp [PCR_Extend, hm])⟩
  · simp only [PCR_Unbind, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq] at hm
    obtain ⟨u, hult, hu⟩ := prem_get hstep 0 (by simp [PCR_Unbind])
    simp only [PCR_Unbind, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact ih u (by omega) hu

end

theorem Unbind_PCR_charn_proof : Unbind_PCR_charn := by
  rintro tr h - - x sk m i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CreateKey, PCR_CertKey, PCR_Unbind, Alice_Init] at hm; done)
  simp only [PCR_Unbind, List.mem_singleton, Action.PCR_Unbind.injEq] at hm
  obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [PCR_Unbind])
  simp only [PCR_Unbind, List.getElem_cons_zero, Prem.fact] at hu
  rw [hm.1]
  exact pcr_origin hes u hu

/-! ## `exclusive_secrets`: labels, usages and predicates -/

def aikUsage : Usage := { type := "TPMAik", tag := "", data := none }
def tabUsage (x : Bytes) : Usage := { type := "TPMKey", tag := "", data := some x }
def secUsage (x : Bytes) : Usage := { type := "TPMSecret", tag := "", data := some x }

theorem tabUsage_inj {a b : Bytes} (h : tabUsage a = tabUsage b) : a = b := by
  simp only [tabUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem secUsage_inj {a b : Bytes} (h : secUsage a = secUsage b) : a = b := by
  simp only [secUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- Corrupt once the TPM unbinds `m`. -/
def unbLabel (m : Bytes) : Label where
  IsCorrupt tr := ∃ j x sk, ActionAt tr j (LAction.user (Action.PCR_Unbind x sk m))
  isCorrupt_mono _ _ hle := fun ⟨j, x, sk, h⟩ => ⟨j, x, sk, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred u m tr := ∀ x, u = tabUsage x → m.WellFormed tr ∧ m.label tr = unbLabel m ∧ m.HasUsage (secUsage x) tr
  signPred u m tr := u = aikUsage → ∀ x p, m = ⟪pub "certkey", x, p⟫ →
    ∃ sk, p = pk(sk) ∧ sk.WellFormed tr ∧ sk.label tr = Label.secret ∧ sk.HasUsage (tabUsage x) tr
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h x hx
    obtain ⟨hw, hl, hu⟩ := h x hx
    exact ⟨Bytes.WellFormed.mono m tr1 tr2 hle hw, by rw [← Bytes.label.mono m tr1 tr2 hle hw]; exact hl,
      Bytes.HasUsage.mono m _ tr1 tr2 hw hle hu⟩
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h hu x p hm
    obtain ⟨sk, hp, hw, hl, hus⟩ := h hu x p hm
    exact ⟨sk, hp, Bytes.WellFormed.mono sk tr1 tr2 hle hw, by rw [← Bytes.label.mono sk tr1 tr2 hle hw]; exact hl,
      Bytes.HasUsage.mono sk _ tr1 tr2 hw hle hus⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key-table key bound to the PCR value `x`: secret, with the usage that names `x`. -/
def keyTab (sk x : Bytes) (tr : ProofTrace) : Prop :=
  sk.Invariant tr ∧ sk.label tr = Label.secret ∧ sk.HasUsage (tabUsage x) tr

/-- The attestation identity key: secret, with its usage. -/
def aikInv (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage aikUsage tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .PCR _ => True
    | .AIK k => aikInv k tr
    | .KeyTable x sk => keyTab sk x tr ∧ x.Invariant tr ∧ ∃ b, x = h(⟪pub "pcr0", b⟫)
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | PCR v => trivial
    | AIK k => exact lift3 hle h
    | KeyTable x sk => exact ⟨lift3 hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1, h.2.2⟩

/-- Alice's secrets: labels, and usages that name the PCR values of her certified keys. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secrets s0 s1 => s0 = freshAt (tr.length - 2) ∧ s1 = freshAt (tr.length - 1) ∧
        s0.Invariant tr ∧ s1.Invariant tr ∧ s0.label tr = unbLabel s0 ∧ s1.label tr = unbLabel s1 ∧
        ∃ x0 x1, LAction.user (Action.InEq x0 x1) ∈ acts ∧ s0.HasUsage (secUsage x0) tr ∧
          s1.HasUsage (secUsage x1) tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_inj' {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) :
    a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem h_inj {a b : Bytes} (h : h(a) = h(b)) : a = b := by
  rw [eh, eh] at h; simpa using (node_inj h).2

theorem h_ne_pub {a : Bytes} {s : String} : h(a) ≠ pub s := by
  rw [eh]; intro e
  have h := isPub_pub s
  rw [← e] at h
  simp [isPub, bytes_disjoint.lit_node] at h

/-- The usage of a secret value. -/
theorem secret_usage {k : Bytes} {tr : ProofTrace} {u : Usage} (hl : k.label tr = Label.secret)
    (h : k.HasUsage u tr) : k.usage tr = u := by
  rcases h with hu | hu
  · exact hu
  · rw [hl] at hu; exact (secret_not_pub hu).elim

/-! ## The rules keep the invariant -/

theorem init_ok : RuleInvF PCR_Init (fun _ _ => (fun _ => Label.secret, aikUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, PCR_Init, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [PCR_Init, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact trivial
    · exact h0
  · intro o ho
    simp only [PCR_Init, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

theorem extend_ok : RuleInvF PCR_Extend (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, PCR_Extend, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [PCR_Extend]⟩⟩
  intro c hc
  simp only [PCR_Extend, List.mem_singleton] at hc
  subst hc
  exact trivial⟩

theorem createKey_ok : RuleInvF PCR_CreateKey
    (fun σ _ => (fun _ => Label.secret, tabUsage h(⟪pub "pcr0", σ.a⟫))) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, PCR_CreateKey, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [PCR_CreateKey]⟩
  intro c hc
  simp only [PCR_CreateKey, List.mem_singleton] at hc
  subst hc
  have ha : σ.a.Publishable tr' := isPub_publishable hwf _
  have hx : h(⟪pub "pcr0", σ.a⟫).Publishable tr' :=
    app_publishable sig_known _ _ (by
      simp only [List.mem_singleton, forall_eq]
      exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, ha⟩))
  exact ⟨h0, hx.1, _, rfl⟩⟩

theorem certKey_ok : RuleInvF PCR_CertKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.AIK σ.aik))) (by simp [PCR_CertKey])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.KeyTable σ.x σ.sk))) (by simp [PCR_CertKey])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : aikInv σ.aik tr := h1
  have hk : keyTab σ.sk σ.x tr := h2.1
  have hxi : σ.x.Invariant tr := h2.2.1
  refine ⟨by simp [eventInv_mkInstance, PCR_CertKey, ActInv.inv], fun tr' hle _ _ => ⟨by simp [PCR_CertKey], ?_⟩⟩
  intro o ho
  simp only [PCR_CertKey, List.mem_singleton] at ho
  subst ho
  have ha := lift3 hle h1
  have hk' := lift3 hle hk
  have hxi' := Bytes.Invariant.mono_fast _ _ _ hle hxi
  have hpk : pk(σ.sk).Invariant tr' := by rw [epk]; exact (pk_publishable hk'.1).1
  have hm : ⟪pub "certkey", σ.x, pk(σ.sk)⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by simp [hxi', hpk, (pub_publishable _ _).1])
  rw [esign]
  refine sign_publishable hm ha.1 (.inl ?_)
  intro _ x p he
  obtain ⟨-, rfl, rfl⟩ := tuple3_inj' he
  exact ⟨σ.sk, rfl, Bytes.wellFormed_of_invariant _ _ hk'.1, hk'.2.1, hk'.2.2⟩⟩

theorem unbind_ok : RuleInvF PCR_Unbind (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.KeyTable σ.x σ.sk))) (by simp [PCR_Unbind])
  have h3 := hprems (Prem.linear (LFact.In aenc(σ.m, pk(σ.sk)))) (by simp [PCR_Unbind])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h2 h3
  have hk : keyTab σ.sk σ.x tr := h2.1
  refine ⟨by simp [eventInv_mkInstance, PCR_Unbind, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [PCR_Unbind, List.mem_singleton] at hc
    subst hc
    exact trivial
  · intro o ho
    simp only [PCR_Unbind, List.mem_singleton] at ho
    subst ho
    have hacc : ActionAt tr'.erase tr.length (LAction.user (Action.PCR_Unbind σ.x σ.sk σ.m)) :=
      actionAt_of_loggedAt hlog (by simp [PCR_Unbind])
    rw [eaenc, epk] at h3
    obtain ⟨hmi, henc⟩ := aenc_inv h3
    rcases henc with ⟨-, hp⟩ | hpub
    · obtain ⟨hw, hl, -⟩ := hp σ.x (secret_usage hk.2.1 hk.2.2)
      refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hmi, ?_⟩
      rw [← Bytes.label.mono σ.m tr tr' hle hw, hl]
      exact fun trL hL _ => ⟨tr.length, σ.x, σ.sk, actionAt_later hL hacc⟩
    · exact Bytes.Publishable.mono_fast _ tr tr' hle hpub⟩

/-- The labels and usages of Alice's secrets. -/
def aliceL (x0 x1 : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  (fun v => unbLabel v, if i = 0 then secUsage x0 else secUsage x1)

theorem alice_ok : RuleInvF Alice_Init (fun σ i => aliceL σ.x0 σ.x1 i) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.AIK σ.aik))) (by simp [Alice_Init])
  have h2 := hprems (Prem.linear (LFact.In sign(⟪pub "certkey", σ.x0, σ.pk0⟫, σ.aik)))
    (by simp [Alice_Init])
  have h3 := hprems (Prem.linear (LFact.In sign(⟪pub "certkey", σ.x1, σ.pk1⟫, σ.aik)))
    (by simp [Alice_Init])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  have h1 : aikInv σ.aik tr := h1
  have hx : fr[0].Invariant tr ∧ fr[0].label tr = unbLabel fr[0] ∧ fr[0].HasUsage (secUsage σ.x0) tr :=
    hfr 0 (by decide)
  have hy : fr[1].Invariant tr ∧ fr[1].label tr = unbLabel fr[1] ∧ fr[1].HasUsage (secUsage σ.x1) tr :=
    hfr 1 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 2) := (hfresh 0 (by decide)).2
  have hy1 : fr[1] = freshAt (tr.length - 1) := by
    have := (hfresh 1 (by decide)).2
    have hl := freshAt_wellFormed (this ▸ Bytes.wellFormed_of_invariant _ _ hy.1)
    have hn : Alice_Init.nFresh = 2 := rfl
    rw [this]; congr 1; omega
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Alice_Init, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact trivial
    · exact ⟨hx0, hy1, hx.1, hy.1, hx.2.1, hy.2.1, σ.x0, σ.x1, by simp [Alice_Init], hx.2.2, hy.2.2⟩
  have hx' := lift3 hle hx
  have hy' := lift3 hle hy
  have ha := lift3 hle h1
  have hau : σ.aik.usage tr' = aikUsage := secret_usage ha.2.1 ha.2.2
  -- the key behind a certificate
  have cert : ∀ x p, sign(⟪pub "certkey", x, p⟫, σ.aik).Publishable tr →
      ∃ sk, p = pk(sk) ∧ keyTab sk x tr' := by
    intro x p hc
    have hc' := Bytes.Publishable.mono_fast _ tr tr' hle hc
    rw [esign] at hc'
    have hti : ⟪pub "certkey", x, p⟫.Invariant tr' :=
      ((node_Invariant _ _ _).1 hc'.1).1 _ (by simp)
    have hpi : p.Invariant tr' := tuple_args_Invariant sig_known rfl hti p (by simp)
    rcases sign_inv hc' with hsg | hpub
    · rw [hau] at hsg
      obtain ⟨sk, rfl, -, hl, hu⟩ := hsg rfl x p rfl
      rw [epk] at hpi
      have hski : sk.Invariant tr' := ((node_Invariant _ _ _).1 hpi).1 sk (by simp)
      exact ⟨sk, rfl, hski, hl, hu⟩
    · have := hpub.2
      rw [ha.2.1] at this
      exact (secret_not_pub this).elim
  have enc : ∀ (s x p : Bytes), sign(⟪pub "certkey", x, p⟫, σ.aik).Publishable tr →
      s.Invariant tr' → s.label tr' = unbLabel s → s.HasUsage (secUsage x) tr' →
      aenc(s, p).Publishable tr' := by
    intro s x p hc hsi hsl hsu
    obtain ⟨sk, rfl, hk⟩ := cert x p hc
    rw [epk, eaenc]
    refine aenc_publishable hsi hk.1 (Bytes.wellFormed_of_invariant _ _ hk.1) (.inl ⟨?_, ?_⟩)
    · rw [hk.2.1]; exact fun _ _ h => (Label.not_isCorrupt_secret _ h).elim
    · intro x2 hx2
      rw [secret_usage hk.2.1 hk.2.2] at hx2
      obtain rfl := tabUsage_inj hx2
      exact ⟨Bytes.wellFormed_of_invariant _ _ hsi, hsl, hsu⟩
  refine ⟨by simp [Alice_Init], ?_⟩
  intro o ho
  simp only [Alice_Init, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact enc _ _ _ h2 hx'.1 hx'.2.1 hx'.2.2
  · exact enc _ _ _ h3 hy'.1 hy'.2.1 hy'.2.2⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toU⟩
  · exact ⟨_, extend_ok.toU⟩
  · exact ⟨_, createKey_ok.toU⟩
  · exact ⟨_, certKey_ok.toU⟩
  · exact ⟨_, unbind_ok.toU⟩
  · exact ⟨_, alice_ok.toU⟩

/-! ## The PCR register: one chain of extensions -/

/-- The PCR value `w` extends `v`. -/
inductive Ext : Bytes → Bytes → Prop
  | refl (v : Bytes) : Ext v v
  | step {v w : Bytes} (y : Bytes) : Ext v w → Ext v h(⟪w, y⟫)

theorem ext_trans {a b c : Bytes} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  induction h2 with
  | refl => exact h1
  | step y _ ih => exact .step y ih

theorem ext_inv {v w : Bytes} (h : Ext v w) : w = v ∨ ∃ w' y, w = h(⟪w', y⟫) ∧ Ext v w' := by
  cases h with
  | refl => exact .inl rfl
  | step y h' => exact .inr ⟨_, y, rfl, h'⟩

/-- **Two PCR values extended once from `'pcr0'`, the first extending into the second, are equal.** -/
theorem depth1 {a b : Bytes}
    (h : Ext h(⟪pub "pcr0", a⟫) h(⟪pub "pcr0", b⟫)) : a = b := by
  rcases ext_inv h with he | ⟨w', y, he, h'⟩
  · exact (pair_inj' (h_inj he)).2.symm
  · obtain ⟨rfl, -⟩ := pair_inj' (h_inj he)
    rcases ext_inv h' with he' | ⟨w'', y', he', -⟩
    · exact (h_ne_pub he'.symm).elim
    · exact (h_ne_pub he'.symm).elim

section Chain

variable {es : List (Entry Fact Action)}

/-- A `PCR` fact stored at `t`. -/
def tokP (es : List (Entry Fact Action)) (t : Nat) : Prop := ∃ v, es[t]? = some (.st (.user (Fact.PCR v)))

/-- The step at `e` consumes the fact at `t` (its first linear premise). -/
def consP (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ ri : RuleInstance Action, es[e]? = some (.ev ri) ∧ ri.linear[0]? = some t

/-- The `PCR_Extend` or `PCR_Unbind` step at `e` consumes the PCR value at `t` and stores an extension
    of it at `e + 1`. -/
def loopP (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  consP es e t ∧ t < e ∧ tokP es t ∧ ∀ v w, es[t]? = some (.st (.user (Fact.PCR v))) →
    es[e + 1]? = some (.st (.user (Fact.PCR w))) → Ext v w

theorem pcr_eq {t : Nat} {v w : Bytes} (h1 : es[t]? = some (.st (.user (Fact.PCR v))))
    (h2 : es[t]? = some (.st (.user (Fact.PCR w)))) : v = w := by
  rw [h1] at h2; simpa using h2

/-- A stored PCR value: from `PCR_Init`, or from a step that extends (or keeps) an earlier one. -/
theorem pcr_step (hes : ReachableE rules es) {t : Nat} {v : Bytes} (ht : es[t]? = some (.st (.user (Fact.PCR v)))) :
    (∃ pre σ hs, StepAt rules es pre PCR_Init σ hs ∧ t = pre.length + PCR_Init.nFresh + 1 + 0) ∨
    ∃ e t', loopP es e t' ∧ t = e + 1 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CreateKey, PCR_CertKey, PCR_Unbind, Alice_Init] at hm; done)
  · simp only [PCR_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => exact .inl ⟨pre, σ, hs, hstep, rfl⟩
    | 1, _ => simp at hf
  · simp only [PCR_Extend, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 2 := by have := hstep.checks.1; simpa [PCR_Extend] using this
      match hs, hln with
      | [h0, h1], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Extend]))
        simp only [PCR_Extend, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + PCR_Extend.nFresh, h0, ⟨⟨_, hstep.event,
          by simp [Rule.instAt, mkInstance, PCR_Extend, Prem.isLinear]⟩, by simp [PCR_Extend]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .step _ (.refl _)
  · simp only [PCR_Unbind, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [PCR_Unbind] using this
      match hs, hln with
      | [h0, h1, h2], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Unbind]))
        simp only [PCR_Unbind, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + PCR_Unbind.nFresh, h0, ⟨⟨_, hstep.event,
          by simp [Rule.instAt, mkInstance, PCR_Unbind, Prem.isLinear]⟩, by simp [PCR_Unbind]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .refl _

/-- **`PCR_Init` comes before every stored PCR value.** -/
theorem pcr_init (hes : ReachableE rules es) : ∀ t, tokP es t →
    ∃ pre σ hs, StepAt rules es pre PCR_Init σ hs ∧ pre.length + PCR_Init.nFresh + 1 + 0 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  rintro ⟨v, ht⟩
  rcases pcr_step hes ht with ⟨pre, σ, hs, hst, rfl⟩ | ⟨e, t', ⟨-, hlt, htok, -⟩, rfl⟩
  · exact ⟨pre, σ, hs, hst, Nat.le_refl _⟩
  · obtain ⟨p, σ', hs', hst', hle⟩ := ih t' (by omega) htok
    exact ⟨p, σ', hs', hst', by omega⟩

/-- `PCR_Init` happens once (restriction `UniqueInit_unique`). -/
theorem init_unique (hres : UniqueInit_unique (build es)) {pre pre' : List (Entry Fact Action)}
    {σ σ' : PCR_Init.Vars} {hs hs' : List Nat}
    (h : StepAt rules es pre PCR_Init σ hs) (h' : StepAt rules es pre' PCR_Init σ' hs') :
    pre.length = pre'.length := by
  have e1 := act_of_step h (a := Action.UniqueInit) (by simp [PCR_Init])
  have e2 := act_of_step h' (a := Action.UniqueInit) (by simp [PCR_Init])
  have : pre.length + PCR_Init.nFresh = pre'.length + PCR_Init.nFresh := hres _ _ ⟨e2, e1⟩
  omega

/-- **The PCR values form one chain** (`chain_order`). -/
theorem chainP (hes : ReachableE rules es) (hl : LinearE es) (hres : UniqueInit_unique (build es)) :
    ∀ t2 t1, tokP es t1 → tokP es t2 → t1 < t2 → ∃ e, loopP es e t1 ∧ e < t2 := by
  intro t2 t1 h1 h2 hlt
  obtain ⟨p, σ0, hs0, hst0, -⟩ := pcr_init hes t1 h1
  refine chain_order (tok := tokP es) (cons := consP es) (loop := loopP es)
    (t0 := p.length + PCR_Init.nFresh + 1 + 0) (fun e t h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ ?_ ?_ t2 t1 h1 h2 hlt
  · rintro t ⟨v, ht⟩
    rcases pcr_step hes ht with ⟨pre, σ, hs, hst, rfl⟩ | h
    · exact .inl (by rw [init_unique hres hst hst0])
    · exact .inr h
  · intro t ht
    obtain ⟨q, σ', hs', hst', hle⟩ := pcr_init hes t ht
    have := init_unique hres hst' hst0
    omega
  · rintro e e' t ⟨ri, hri, hli⟩ ⟨ri', hri', hli'⟩
    exact (hl e e' 0 0 t ri ri' hri hri' hli hli').1

/-- **A later PCR value extends an earlier one.** -/
theorem ext_chain (hes : ReachableE rules es) (hl : LinearE es) (hres : UniqueInit_unique (build es)) :
    ∀ (t2 t1 : Nat) {v1 v2 : Bytes}, es[t1]? = some (.st (.user (Fact.PCR v1))) →
      es[t2]? = some (.st (.user (Fact.PCR v2))) → t1 ≤ t2 → Ext v1 v2 := by
  intro t2
  induction t2 using Nat.strongRecOn with
  | _ t2 ih =>
  intro t1 v1 v2 h1 h2 hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · obtain rfl := pcr_eq h1 h2; exact .refl _
  rcases pcr_step hes h2 with ⟨pre, σ, hs, hst, rfl⟩ | ⟨e2, t3, ⟨hc3, hlt3, ⟨v3, ht3⟩, hrel⟩, rfl⟩
  · obtain ⟨q, σ', hs', hst', hq⟩ := pcr_init hes t1 ⟨v1, h1⟩
    have := init_unique hres hst' hst
    omega
  · have hext := hrel v3 v2 ht3 h2
    rcases Nat.lt_or_ge t3 t1 with h31 | h13
    · obtain ⟨e, ⟨hce, -, -, -⟩, hlte⟩ := chainP hes hl hres t1 t3 ⟨v3, ht3⟩ ⟨v1, h1⟩ h31
      obtain ⟨ri, hri, hli⟩ := hce
      obtain ⟨ri', hri', hli'⟩ := hc3
      have := (hl e e2 0 0 t3 ri ri' hri hri' hli hli').1
      omega
    · exact ext_trans (ih t3 (by omega) t1 h1 ht3 h13) hext

end Chain

/-! ## The first unbinding of a secret -/

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

/-- The first unbinding of a value labelled `unbLabel`: the TPM's PCR value was a key-table value
    `h('pcr0', b)`, which the value's usage names. -/
theorem first_unbind {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) (hreach : ReachableE rules es) {m x sk : Bytes} {a : Nat}
    (ha : ActionAt trP.erase a (LAction.user (Action.PCR_Unbind x sk m)))
    (hmin : ∀ a', a' < a → ¬ ∃ x' sk', ActionAt trP.erase a' (LAction.user (Action.PCR_Unbind x' sk' m)))
    (hlab : m.label trP = unbLabel m) :
    ∃ (t h1 : Nat) (b : Bytes), es[t]? = some (Entry.st (LFact.user (Fact.PCR x)) : Entry Fact Action) ∧
      x = h(⟪pub "pcr0", b⟫) ∧ h1 < a ∧ m.WellFormed (trP.prefix h1) ∧
      m.usage trP = secUsage x := by
  have ha' := ha
  rw [hes] at ha'
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 ha'
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hreach hri hmem
  have early : ∀ h1, h1 < pre.length + r.nFresh → m.WellFormed (trP.prefix h1) →
      (m.label (trP.prefix h1)).CanFlow Label.pub (trP.prefix h1).erase → False := by
    intro h1 hlt hwf hc
    have hc' := corrupt_of_canFlow hc
    rw [label_trP hwf, hlab, Trace.erase_prefix] at hc'
    obtain ⟨a', x', sk', ha'⟩ := hc'
    obtain ⟨hlt', ha''⟩ := actionAt_prefix ha'
    exact hmin a' (by omega) ⟨x', sk', ha''⟩
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CreateKey, PCR_CertKey, Alice_Init] at hact; done)
  simp only [PCR_Unbind, List.mem_singleton, Action.PCR_Unbind.injEq] at hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [PCR_Unbind] using this
  match hs, hln with
  | [h0, h1, h2], _ =>
    obtain ⟨-, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Unbind]))
    obtain ⟨-, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [PCR_Unbind]))
    obtain ⟨hlt2, hf2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [PCR_Unbind]))
    simp only [PCR_Unbind, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf1 hf2 hlt2
    have hkt : keyTab σ.sk σ.x trP ∧ σ.x.Invariant trP ∧ ∃ b, σ.x = h(⟪pub "pcr0", b⟫) :=
      stored_es hinv hes hf1
    obtain ⟨hk, -, b, hb⟩ := hkt
    have hmsg := stored_inv hinv (i := h2) (f := LFact.In aenc(σ.m, pk(σ.sk)))
      (by rw [hes, at?_build_st trace_disjoint es h2, hf2]; rfl)
    simp only [stateInv_In, eaenc, epk] at hmsg
    obtain ⟨hmi, henc⟩ := aenc_inv hmsg
    have hmw := Bytes.wellFormed_of_invariant _ _ hmi
    rcases henc with ⟨-, hp⟩ | hpub
    · have hski : σ.sk.Invariant (trP.prefix h2) := by
        have := ((node_Invariant _ _ _).1 hmsg.1).1 (node "pk" [σ.sk]) (by simp)
        exact ((node_Invariant _ _ _).1 this).1 σ.sk (by simp)
      have hu : σ.sk.usage (trP.prefix h2) = tabUsage σ.x := by
        rw [Bytes.usage.mono σ.sk _ _ (Trace.prefix_le trP h2) (Bytes.wellFormed_of_invariant _ _ hski)]
        exact secret_usage hk.2.1 hk.2.2
      obtain ⟨-, -, hmu⟩ := hp σ.x hu
      rcases hmu with hmu | hmc
      · refine ⟨h0, h2, b, hf0, hb, hlt2, hmw, ?_⟩
        rw [← Bytes.usage.mono σ.m _ _ (Trace.prefix_le trP h2) hmw]; exact hmu
      · exact (early h2 hlt2 hmw hmc).elim
    · exact (early h2 hlt2 hmw hpub.2).elim

/-- A least element of a nonempty set of naturals. -/
theorem exists_min {P : Nat → Prop} : (∃ n, P n) → ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hpm⟩ := h; exact ih m hm hpm
    · exact ⟨n, hn, fun m hm hpm => h ⟨m, hm, hpm⟩⟩

/-- **`exclusive_secrets`**, proven with Bob DyLean's methodology: if both of Alice's secrets were
    known, both were unbound, the first unbinding of each with the TPM in the PCR value of the key
    Alice used for it, `h('pcr0', b0)` and `h('pcr0', b1)`; one of these PCR values extends the
    other, so they are equal, but Alice checked that they differ. -/
theorem exclusive_secrets_proof : exclusive_secrets := by
  rintro tr h hlin hres ⟨s0, s1, i, d0, d1, hi, hk0, hk1⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes ▸ hlin)
  obtain ⟨ri, hri, -, hs0, hs1, hs0i, hs1i, hl0, hl1, x0, x1, hineq, hu0, hu1⟩ := act_inv hinv hi
  have hne : x0 ≠ x1 := by
    intro e; subst e
    exact hres.2.1 _ i ⟨ri, hri, hineq⟩
  have hil : (trP.prefix i).length = i := by
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
    rw [Trace.length_erase] at this
    simp only [Trace.length_prefix]; omega
  rw [hil] at hs0 hs1
  -- one secret: its first unbinding was in the PCR value its usage names
  have side : ∀ (s x : Bytes), s.Invariant (trP.prefix i) → s.label (trP.prefix i) = unbLabel s →
      s.HasUsage (secUsage x) (trP.prefix i) → (s = freshAt (i - 2) ∨ s = freshAt (i - 1)) →
      (∃ k, ActionAt trP.erase k (LAction.K s : LAction Action)) →
      ∃ (t : Nat) (b : Bytes), es[t]? = some (Entry.st (LFact.user (Fact.PCR x)) : Entry Fact Action) ∧
        x = h(⟪pub "pcr0", b⟫) := by
    intro s x hsi hsl hsu hsf ⟨k, hk⟩
    have hsw := Bytes.wellFormed_of_invariant _ _ hsi
    have hlab : s.label trP = unbLabel s := by rw [← label_trP hsw]; exact hsl
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hlab] at hkc
    have hex : ∃ a, ∃ x' sk', ActionAt trP.erase a (LAction.user (Action.PCR_Unbind x' sk' s)) := hkc
    obtain ⟨a, ⟨x', sk', ha⟩, hmin⟩ := exists_min hex
    obtain ⟨t, h1, b, ht, hb, hlt, hwf, hus⟩ := first_unbind hinv hes hreach ha hmin hlab
    rcases hsu with hu | hc
    · have hu' : s.usage trP = secUsage x := by
        rw [← Bytes.usage.mono s _ _ (Trace.prefix_le trP i) hsw]; exact hu
      obtain rfl := secUsage_inj (hu'.symm.trans hus)
      exact ⟨t, b, ht, hb⟩
    · -- unbound before Alice's step: the first unbinding is before `i`, but `s` was well-formed before it
      exfalso
      have hc' := corrupt_of_canFlow hc
      rw [hsl, Trace.erase_prefix] at hc'
      obtain ⟨a', x'', sk'', ha'⟩ := hc'
      obtain ⟨hai, ha''⟩ := actionAt_prefix ha'
      have hale : a ≤ a' := Nat.le_of_not_lt (fun h => hmin a' h ⟨x'', sk'', ha''⟩)
      have hal : a' < trP.length := by
        obtain ⟨r', hr', -⟩ := ha''
        have := Trace.lt_length_of_eventLoggedAt _ _ _ hr'
        rwa [Trace.length_erase] at this
      rcases hsf with rfl | rfl
      · have := freshAt_wellFormed hwf
        simp only [Trace.length_prefix] at this
        omega
      · have := freshAt_wellFormed hwf
        simp only [Trace.length_prefix] at this
        omega
  obtain ⟨t0, b0, ht0, hb0⟩ := side s0 x0 hs0i hl0 hu0 (.inl hs0) ⟨d0, hk0⟩
  obtain ⟨t1, b1, ht1, hb1⟩ := side s1 x1 hs1i hl1 hu1 (.inr hs1) ⟨d1, hk1⟩
  have hres' : UniqueInit_unique (build es) := by rw [← hes]; exact hres.1
  rcases Nat.le_total t0 t1 with h01 | h10
  · have he := ext_chain hreach hl hres' t1 t0 ht0 ht1 h01
    rw [hb0, hb1] at he
    exact hne (by rw [hb0, hb1, depth1 he])
  · have he := ext_chain hreach hl hres' t0 t1 ht1 ht0 h10
    rw [hb0, hb1] at he
    exact hne (by rw [hb0, hb1, depth1 he])

end TPM_Exclusive_Secrets
