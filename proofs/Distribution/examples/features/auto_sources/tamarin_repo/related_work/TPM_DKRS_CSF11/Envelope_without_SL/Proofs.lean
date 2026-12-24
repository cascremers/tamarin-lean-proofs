/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/related_work/TPM_DKRS_CSF11/Envelope/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/related_work/TPM_DKRS_CSF11/Envelope.spthy` without its sources lemma.
  Tamarin does not decide `PCR_Write_charn`, `Secret_and_Denied_exclusive` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): `PCR_Write_charn` and `Secret_and_Denied_exclusive` of
  `examples/related_work/TPM_DKRS_CSF11/Envelope.spthy` (and its `auto-sources` copy), without
  hypotheses.

  `PCR_Write_charn`: the rules that store a new PCR value `PCR(v)` (`PCR_Init`, `PCR_Extend`,
  `Alice1`) log `PCR_Write(v)`; the others that store `PCR(x)` read it first. So every stored
  `PCR(x)` was written (induction on positions), and so is every value read.

  `Secret_and_Denied_exclusive`, with Bob DyLean's methodology: the attestation identity key and the
  locked keys are secret; a certificate names a locked key whose usage names its PCR value, and a
  quote of `x` was made when the TPM read `x` (signature predicate). Alice's secret is corrupt once
  the TPM unbinds it, with the usage that names `h(h('pcr0', n), 'obtain')`. If Alice accepted a
  quote of `h(h('pcr0', n), 'deny')` for her secret, that value was a PCR value; if the attacker
  knows the secret, it was unbound, the first time on Alice's ciphertext (otherwise it was known,
  so unbound, earlier), in the PCR value `h(h('pcr0', n), 'obtain')`. The PCR facts form one chain
  (`PCR_Init` once, `PCR_Init_unique`; each PCR fact is consumed once; `chain_order`), along which
  each value extends the earlier ones (`Ext`), so the two values are equal: `'obtain' = 'deny'`.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.TPM_DKRS_CSF11.Envelope_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace TPM_Envelope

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

/-- **Every stored PCR value was written.** -/
theorem pcr_written (hes : ReachableE rules es) : ∀ t : Nat, ∀ {x : Bytes},
    es[t]? = some (.st (.user (Fact.PCR x))) → ∃ j, ActionAt (build es) j (LAction.user (Action.PCR_Write x)) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro x ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice2, Alice3, CreateLockedKey] at hm; done)
  · simp only [PCR_Init, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq, reduceCtorEq] at hm
    exact ⟨_, act_of_step hstep (by simp [PCR_Init, hm])⟩
  · simp only [PCR_Extend, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq, reduceCtorEq] at hm
    exact ⟨_, act_of_step hstep (by simp [PCR_Extend, hm])⟩
  · simp only [PCR_Quote, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq] at hm
    obtain ⟨u, hult, hu⟩ := prem_get hstep 0 (by simp [PCR_Quote])
    simp only [PCR_Quote, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact ih u (by omega) hu
  · simp only [PCR_Unbind, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq] at hm
    obtain ⟨u, hult, hu⟩ := prem_get hstep 0 (by simp [PCR_Unbind])
    simp only [PCR_Unbind, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact ih u (by omega) hu
  · simp only [Alice1, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq, reduceCtorEq] at hm
    exact ⟨_, act_of_step hstep (by simp [Alice1, hm])⟩
  · simp only [CreateLockedKey, List.mem_cons, List.not_mem_nil, or_false, Fact.PCR.injEq, reduceCtorEq] at hm
    obtain ⟨u, hult, hu⟩ := prem_get hstep 0 (by simp [CreateLockedKey])
    simp only [CreateLockedKey, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact ih u (by omega) hu

end

theorem PCR_Write_charn_proof : PCR_Write_charn := by
  rintro tr h - - x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice2, Alice3, CreateLockedKey] at hm; done)
  · simp only [PCR_Quote, List.mem_cons, List.not_mem_nil, or_false, Action.PCR_Read.injEq,
      ] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [PCR_Quote])
    simp only [PCR_Quote, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact pcr_written hes u hu
  · simp only [PCR_Unbind, List.mem_cons, List.not_mem_nil, or_false, Action.PCR_Read.injEq, reduceCtorEq,
      false_or] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [PCR_Unbind])
    simp only [PCR_Unbind, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact pcr_written hes u hu
  · simp only [CreateLockedKey, List.mem_cons, List.not_mem_nil, or_false, Action.PCR_Read.injEq,
      ] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [CreateLockedKey])
    simp only [CreateLockedKey, List.getElem_cons_zero, Prem.fact] at hu
    rw [hm]
    exact pcr_written hes u hu

/-! ## `Secret_and_Denied_exclusive`: labels, usages and predicates -/

def aikUsage : Usage := { type := "TPMAik", tag := "", data := none }
def tabUsage (x : Bytes) : Usage := { type := "TPMKey", tag := "", data := some x }
def secUsage (x : Bytes) : Usage := { type := "TPMSecret", tag := "", data := some x }

theorem tabUsage_inj {a b : Bytes} (h : tabUsage a = tabUsage b) : a = b := by
  simp only [tabUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem secUsage_inj {a b : Bytes} (h : secUsage a = secUsage b) : a = b := by
  simp only [secUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The PCR value of the key that Alice uses (`obtain`) and that she accepts a quote of (`deny`). -/
abbrev lockO (n : Bytes) : Bytes := h(⟪h(⟪pub "pcr0", n⟫), pub "obtain"⟫)
abbrev lockD (n : Bytes) : Bytes := h(⟪h(⟪pub "pcr0", n⟫), pub "deny"⟫)

/-- Corrupt once the TPM unbinds `m`. -/
def unbLabel (m : Bytes) : Label where
  IsCorrupt tr := ∃ j x sk, ActionAt tr j (LAction.user (Action.PCR_Unbind x sk m))
  isCorrupt_mono _ _ hle := fun ⟨j, x, sk, h⟩ => ⟨j, x, sk, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred u m tr := ∀ x, u = tabUsage x → m.WellFormed tr ∧ m.label tr = unbLabel m ∧ m.HasUsage (secUsage x) tr
  signPred u m tr := u = aikUsage →
    (∀ x p, m = ⟪pub "certkey", x, p⟫ →
      ∃ sk, p = pk(sk) ∧ sk.WellFormed tr ∧ sk.label tr = Label.secret ∧ sk.HasUsage (tabUsage x) tr) ∧
    (∀ x, m = ⟪pub "certpcr", x⟫ → ∃ j, ActionAt tr.erase j (LAction.user (Action.PCR_Read x)))
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h x hx
    obtain ⟨hw, hl, hu⟩ := h x hx
    exact ⟨Bytes.WellFormed.mono m tr1 tr2 hle hw, by rw [← Bytes.label.mono m tr1 tr2 hle hw]; exact hl,
      Bytes.HasUsage.mono m _ tr1 tr2 hw hle hu⟩
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h hu
    obtain ⟨h1, h2⟩ := h hu
    refine ⟨fun x p hm => ?_, fun x hm => ?_⟩
    · obtain ⟨sk, hp, hw, hl, hus⟩ := h1 x p hm
      exact ⟨sk, hp, Bytes.WellFormed.mono sk tr1 tr2 hle hw, by rw [← Bytes.label.mono sk tr1 tr2 hle hw]; exact hl,
        Bytes.HasUsage.mono sk _ tr1 tr2 hw hle hus⟩
    · obtain ⟨j, hj⟩ := h2 x hm
      exact ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A key-table key locked to the PCR value `x`: secret, with the usage that names `x`. -/
def keyTab (sk x : Bytes) (tr : ProofTrace) : Prop :=
  sk.Invariant tr ∧ sk.label tr = Label.secret ∧ sk.HasUsage (tabUsage x) tr

/-- The attestation identity key: secret, with its usage. -/
def aikInv (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage aikUsage tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .PCR v => v.Publishable tr
    | .PCR_Write _ => True
    | .AIK k => aikInv k tr
    | .KeyTable x sk => keyTab sk x tr ∧ x.Invariant tr
    | .Alice1 _ => True
    | .Alice2 n s => s.Invariant tr ∧ s.label tr = unbLabel s ∧ s.HasUsage (secUsage (lockO n)) tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | PCR v => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | PCR_Write v => trivial
    | AIK k => exact lift3 hle h
    | KeyTable x sk => exact ⟨lift3 hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | Alice1 n => trivial
    | Alice2 n s => exact lift3 hle h

instance actInv : ActInv Action where
  inv _ _ _ := True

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

/-- A certificate is not a quote. -/
theorem cert_ne_quote {x p y : Bytes} : ⟪pub "certkey", x, p⟫ ≠ ⟪pub "certpcr", y⟫ := by
  intro h
  have h' : ⟪pub "certkey", ⟪x, p⟫⟫ = ⟪pub "certpcr", y⟫ := h
  exact pub_ne (by decide) (pair_inj' h').1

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

/-- The PCR value `h(x, y)` of publishable values is publishable. -/
theorem ext_publishable {x y : Bytes} {tr : ProofTrace} (hx : x.Publishable tr) (hy : y.Publishable tr) :
    h(⟪x, y⟫).Publishable tr :=
  app_publishable sig_known _ _ (by
    simp only [List.mem_singleton, forall_eq]
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hx, hy⟩))

/-! ## The rules keep the invariant -/

theorem init_ok : RuleInvF PCR_Init (fun _ _ => (fun _ => Label.secret, aikUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [PCR_Init, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact pub_publishable _ _
    · exact trivial
    · exact h0
  · intro o ho
    simp only [PCR_Init, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

theorem extend_ok : RuleInvF PCR_Extend (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PCR σ.x))) (by simp [PCR_Extend])
  have h2 := hprems (Prem.linear (LFact.In σ.y)) (by simp [PCR_Extend])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have h1 : σ.x.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [PCR_Extend]⟩⟩
  intro c hc
  simp only [PCR_Extend, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ext_publishable (Bytes.Publishable.mono_fast _ _ _ hle h1) (Bytes.Publishable.mono_fast _ _ _ hle h2)
  · exact trivial⟩

theorem certKey_ok : RuleInvF PCR_CertKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.AIK σ.aik))) (by simp [PCR_CertKey])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.KeyTable σ.lock σ.sk))) (by simp [PCR_CertKey])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : aikInv σ.aik tr := h1
  have hk : keyTab σ.sk σ.lock tr := h2.1
  have hxi : σ.lock.Invariant tr := h2.2
  refine ⟨by simp [eventInv_mkInstance, PCR_CertKey], fun tr' hle _ _ => ⟨by simp [PCR_CertKey], ?_⟩⟩
  intro o ho
  simp only [PCR_CertKey, List.mem_singleton] at ho
  subst ho
  have ha := lift3 hle h1
  have hk' := lift3 hle hk
  have hxi' := Bytes.Invariant.mono_fast _ _ _ hle hxi
  have hpk : pk(σ.sk).Invariant tr' := by rw [epk]; exact (pk_publishable hk'.1).1
  have hm : ⟪pub "certkey", σ.lock, pk(σ.sk)⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by simp [hxi', hpk, (pub_publishable _ _).1])
  rw [esign]
  refine sign_publishable hm ha.1 (.inl fun _ => ⟨fun x p he => ?_, fun x he => (cert_ne_quote he).elim⟩)
  obtain ⟨-, rfl, rfl⟩ := tuple3_inj' he
  exact ⟨σ.sk, rfl, Bytes.wellFormed_of_invariant _ _ hk'.1, hk'.2.1, hk'.2.2⟩⟩

theorem quote_ok : RuleInvF PCR_Quote (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PCR σ.x))) (by simp [PCR_Quote])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.AIK σ.aik))) (by simp [PCR_Quote])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.x.Publishable tr := h1
  have h2 : aikInv σ.aik tr := h2
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [PCR_Quote, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h1
  · intro o ho
    simp only [PCR_Quote, List.mem_singleton] at ho
    subst ho
    have ha := lift3 hle h2
    have hx' := Bytes.Publishable.mono_fast _ _ _ hle h1
    have hm : ⟪pub "certpcr", σ.x⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by simp [hx'.1, (pub_publishable _ _).1])
    rw [esign]
    refine sign_publishable hm ha.1 (.inl fun _ => ⟨fun x p he => (cert_ne_quote he.symm).elim, fun x he => ?_⟩)
    obtain ⟨-, rfl⟩ := pair_inj' he
    exact ⟨tr.length, actionAt_of_loggedAt hlog (by simp [PCR_Quote])⟩⟩

theorem unbind_ok : RuleInvF PCR_Unbind (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PCR σ.x))) (by simp [PCR_Unbind])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.KeyTable σ.x σ.sk))) (by simp [PCR_Unbind])
  have h3 := hprems (Prem.linear (LFact.In aenc(σ.m, pk(σ.sk)))) (by simp [PCR_Unbind])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  have h1 : σ.x.Publishable tr := h1
  have hk : keyTab σ.sk σ.x tr := h2.1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [PCR_Unbind, List.mem_singleton] at hc
    subst hc
    exact Bytes.Publishable.mono_fast _ _ _ hle h1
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

theorem alice1_ok : RuleInvF Alice1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PCR σ.x))) (by simp [Alice1])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.x.Publishable tr := h1
  have hn : fr[0].Invariant tr ∧ fr[0].label tr = Label.pub ∧ fr[0].HasUsage Usage.nothing tr := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Alice1]⟩⟩
  have hn' := lift3 hle hn
  have hnp : fr[0].Publishable tr' := ⟨hn'.1, by rw [hn'.2.1]; exact Label.canFlow_refl _ _⟩
  intro c hc
  simp only [Alice1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ext_publishable (Bytes.Publishable.mono_fast _ _ _ hle h1) hnp
  · exact trivial
  · exact trivial⟩

theorem alice2_ok : RuleInvF Alice2 (fun σ _ => (fun v => unbLabel v, secUsage (lockO σ.n))) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.AIK σ.aik))) (by simp [Alice2])
  have h2 := hprems (Prem.linear (LFact.In sign(⟪pub "certkey", lockO σ.n, σ.pk⟫, σ.aik)))
    (by simp [Alice2])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have h1 : aikInv σ.aik tr := h1
  have hx : fr[0].Invariant tr ∧ fr[0].label tr = unbLabel fr[0] ∧ fr[0].HasUsage (secUsage (lockO σ.n)) tr :=
    hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have hx' := lift3 hle hx
  have ha := lift3 hle h1
  have hau : σ.aik.usage tr' = aikUsage := secret_usage ha.2.1 ha.2.2
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Alice2, List.mem_singleton] at hc
    subst hc
    exact hx'
  intro o ho
  simp only [Alice2, List.mem_singleton] at ho
  subst ho
  have hc' := Bytes.Publishable.mono_fast _ tr tr' hle h2
  rw [esign] at hc'
  have hti : ⟪pub "certkey", lockO σ.n, σ.pk⟫.Invariant tr' :=
    ((node_Invariant _ _ _).1 hc'.1).1 _ (by simp)
  have hpi : σ.pk.Invariant tr' := tuple_args_Invariant sig_known rfl hti σ.pk (by simp)
  rcases sign_inv hc' with hsg | hpub
  · rw [hau] at hsg
    obtain ⟨sk, hpk, -, hl, hu⟩ := (hsg rfl).1 _ _ rfl
    rw [hpk, epk] at hpi
    have hski : sk.Invariant tr' := ((node_Invariant _ _ _).1 hpi).1 sk (by simp)
    rw [hpk, epk, eaenc]
    refine aenc_publishable hx'.1 hski (Bytes.wellFormed_of_invariant _ _ hski) (.inl ⟨?_, ?_⟩)
    · rw [hl]; exact fun _ _ h => (Label.not_isCorrupt_secret _ h).elim
    · intro x2 hx2
      rw [secret_usage hl hu] at hx2
      obtain rfl := tabUsage_inj hx2
      exact ⟨Bytes.wellFormed_of_invariant _ _ hx'.1, hx'.2.1, hx'.2.2⟩
  · have := hpub.2
    rw [ha.2.1] at this
    exact (secret_not_pub this).elim⟩

theorem alice3_ok : RuleInvF Alice3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Alice3], by simp [Alice3]⟩⟩⟩

theorem createLockedKey_ok : RuleInvF CreateLockedKey
    (fun σ _ => (fun _ => Label.secret, tabUsage h(⟪σ.x, σ.lock⟫))) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PCR σ.x))) (by simp [CreateLockedKey])
  have h2 := hprems (Prem.linear (LFact.In σ.lock)) (by simp [CreateLockedKey])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have h1 : σ.x.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1' := Bytes.Publishable.mono_fast _ _ _ hle h1
  have h2' := Bytes.Publishable.mono_fast _ _ _ hle h2
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [CreateLockedKey, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h1'
    · exact ⟨h0, (ext_publishable h1' h2').1⟩
  · intro o ho
    simp only [CreateLockedKey, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toU⟩
  · exact ⟨_, extend_ok.toU⟩
  · exact ⟨_, certKey_ok.toU⟩
  · exact ⟨_, quote_ok.toU⟩
  · exact ⟨_, unbind_ok.toU⟩
  · exact ⟨_, alice1_ok.toU⟩
  · exact ⟨_, alice2_ok.toU⟩
  · exact ⟨_, alice3_ok.toU⟩
  · exact ⟨_, createLockedKey_ok.toU⟩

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

theorem ext_pcr0 {v : Bytes} (h : Ext v (pub "pcr0")) : v = pub "pcr0" := by
  rcases ext_inv h with e | ⟨w, y, e, -⟩
  · exact e.symm
  · exact (h_ne_pub e.symm).elim

/-- **Two PCR values extended twice from `'pcr0'`, the first extending into the second, end alike.** -/
theorem depth2 {n n' a b : Bytes}
    (h : Ext h(⟪h(⟪pub "pcr0", n⟫), a⟫)
      h(⟪h(⟪pub "pcr0", n'⟫), b⟫)) : a = b := by
  rcases ext_inv h with he | ⟨w', y, he, h'⟩
  · exact (pair_inj' (h_inj he)).2.symm
  · obtain ⟨rfl, -⟩ := pair_inj' (h_inj he)
    rcases ext_inv h' with he' | ⟨w'', y', he', h''⟩
    · exact (h_ne_pub (pair_inj' (h_inj he')).1.symm).elim
    · obtain ⟨rfl, -⟩ := pair_inj' (h_inj he')
      exact (h_ne_pub (ext_pcr0 h'')).elim

section Chain

variable {es : List (Entry Fact Action)}

/-- A `PCR` fact stored at `t`. -/
def tokP (es : List (Entry Fact Action)) (t : Nat) : Prop := ∃ v, es[t]? = some (.st (.user (Fact.PCR v)))

/-- The step at `e` consumes the fact at `t` (one of its linear premises). -/
def consP (es : List (Entry Fact Action)) (e t : Nat) : Prop :=
  ∃ (ri : RuleInstance Action) (k : Nat), es[e]? = some (.ev ri) ∧ ri.linear[k]? = some t

/-- The step at `e` consumes the PCR value at `t` and stores an extension of it at `e + 1`. -/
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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice2, Alice3,
    CreateLockedKey] at hm; done)
  · simp only [PCR_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => exact .inl ⟨pre, σ, hs, hstep, rfl⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · -- PCR_Extend: its PCR premise is the second linear one
    simp only [PCR_Extend, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [PCR_Extend] using this
      match hs, hln with
      | [h0, h1, h2], _ =>
        obtain ⟨hlt, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [PCR_Extend]))
        simp only [PCR_Extend, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hlt hf1
        refine .inr ⟨pre.length + PCR_Extend.nFresh, h1, ⟨⟨_, 1, hstep.event,
          by simp [Rule.instAt, mkInstance, PCR_Extend, Prem.isLinear]⟩, by simp [PCR_Extend]; omega,
          ⟨_, hf1⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf1 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .step _ (.refl _)
    | 1, _ => simp at hf
  · -- PCR_Quote
    simp only [PCR_Quote, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 2 := by have := hstep.checks.1; simpa [PCR_Quote] using this
      match hs, hln with
      | [h0, h1], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Quote]))
        simp only [PCR_Quote, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + PCR_Quote.nFresh, h0, ⟨⟨_, 0, hstep.event,
          by simp [Rule.instAt, mkInstance, PCR_Quote, Prem.isLinear]⟩, by simp [PCR_Quote]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .refl _
  · -- PCR_Unbind
    simp only [PCR_Unbind, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [PCR_Unbind] using this
      match hs, hln with
      | [h0, h1, h2], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Unbind]))
        simp only [PCR_Unbind, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + PCR_Unbind.nFresh, h0, ⟨⟨_, 0, hstep.event,
          by simp [Rule.instAt, mkInstance, PCR_Unbind, Prem.isLinear]⟩, by simp [PCR_Unbind]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .refl _
  · -- Alice1
    simp only [Alice1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Alice1] using this
      match hs, hln with
      | [h0, h1], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Alice1]))
        simp only [Alice1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + Alice1.nFresh, h0, ⟨⟨_, 0, hstep.event,
          by simp [Rule.instAt, mkInstance, Alice1, Prem.isLinear]⟩, by simp [Alice1]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .step _ (.refl _)
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · -- CreateLockedKey
    simp only [CreateLockedKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.PCR.injEq] at hf
      have hln : hs.length = 2 := by have := hstep.checks.1; simpa [CreateLockedKey] using this
      match hs, hln with
      | [h0, h1], _ =>
        obtain ⟨hlt, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [CreateLockedKey]))
        simp only [CreateLockedKey, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          Prem.fact] at hlt hf0
        refine .inr ⟨pre.length + CreateLockedKey.nFresh, h0, ⟨⟨_, 0, hstep.event,
          by simp [Rule.instAt, mkInstance, CreateLockedKey, Prem.isLinear]⟩, by simp [CreateLockedKey]; omega,
          ⟨_, hf0⟩, ?_⟩, rfl⟩
        intro v' w' hv hw
        obtain rfl := pcr_eq hf0 hv
        obtain rfl := pcr_eq ht hw
        rw [← hf]
        exact .refl _
    | 1, _ => simp at hf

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

/-- `PCR_Init` happens once (restriction `PCR_Init_unique`). -/
theorem init_unique (hres : PCR_Init_unique (build es)) {pre pre' : List (Entry Fact Action)}
    {σ σ' : PCR_Init.Vars} {hs hs' : List Nat}
    (h : StepAt rules es pre PCR_Init σ hs) (h' : StepAt rules es pre' PCR_Init σ' hs') :
    pre.length = pre'.length := by
  have e1 := act_of_step h (a := Action.PCR_Init) (by simp [PCR_Init])
  have e2 := act_of_step h' (a := Action.PCR_Init) (by simp [PCR_Init])
  have : pre.length + PCR_Init.nFresh = pre'.length + PCR_Init.nFresh := hres _ _ ⟨e1, e2⟩
  omega

/-- **The PCR values form one chain** (`chain_order`). -/
theorem chainP (hes : ReachableE rules es) (hl : LinearE es) (hres : PCR_Init_unique (build es)) :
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
  · rintro e e' t ⟨ri, k, hri, hli⟩ ⟨ri', k', hri', hli'⟩
    exact (hl e e' k k' t ri ri' hri hri' hli hli').1

/-- **A later PCR value extends an earlier one.** -/
theorem ext_chain (hes : ReachableE rules es) (hl : LinearE es) (hres : PCR_Init_unique (build es)) :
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
      obtain ⟨ri, k, hri, hli⟩ := hce
      obtain ⟨ri', k', hri', hli'⟩ := hc3
      have := (hl e e2 k k' t3 ri ri' hri hri' hli hli').1
      omega
    · exact ext_trans (ih t3 (by omega) t1 h1 ht3 h13) hext

/-- A value read (`PCR_Read(x)`) is a stored PCR value. -/
theorem read_token (hes : ReachableE rules es) {j : Nat} {x : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.PCR_Read x))) :
    ∃ t : Nat, es[t]? = some (Entry.st (LFact.user (Fact.PCR x)) : Entry Fact Action) := by
  obtain ⟨pre, r, σ, hs, hst, -, hm⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice2, Alice3,
    CreateLockedKey] at hm; done)
  · simp only [PCR_Quote, List.mem_singleton, Action.PCR_Read.injEq] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [PCR_Quote])
    simp only [PCR_Quote, List.getElem_cons_zero, Prem.fact] at hu
    subst hm
    exact ⟨u, hu⟩
  · simp [PCR_Unbind] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [PCR_Unbind])
    simp only [PCR_Unbind, List.getElem_cons_zero, Prem.fact] at hu
    subst hm
    exact ⟨u, hu⟩
  · simp only [CreateLockedKey, List.mem_singleton, Action.PCR_Read.injEq] at hm
    obtain ⟨u, -, hu⟩ := prem_get hst 0 (by simp [CreateLockedKey])
    simp only [CreateLockedKey, List.getElem_cons_zero, Prem.fact] at hu
    subst hm
    exact ⟨u, hu⟩

/-- A stored `Alice2(n, s)`: `s` is the fresh value of the `Alice2` step just before it. -/
theorem alice2_origin (hes : ReachableE rules es) {t : Nat} {n s : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Alice2 n s)))) : ∃ p, s = freshAt p ∧ t = p + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice3,
    CreateLockedKey] at hm; done)
  simp only [Alice2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.Alice2.injEq] at hf
    exact ⟨pre.length, by (rw [← hf.2]; try dsimp only [Alice2.s]; rw [freshVec_get _ _ 0 (by decide)]); rfl, rfl⟩

end Chain

/-! ## The first unbinding of a secret -/

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

/-- The first unbinding of a value labelled `unbLabel`: the TPM's PCR value was a stored one, which
    the value's usage names. -/
theorem first_unbind {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) (hreach : ReachableE rules es) {m x sk : Bytes} {a : Nat}
    (ha : ActionAt trP.erase a (LAction.user (Action.PCR_Unbind x sk m)))
    (hmin : ∀ a', a' < a → ¬ ∃ x' sk', ActionAt trP.erase a' (LAction.user (Action.PCR_Unbind x' sk' m)))
    (hlab : m.label trP = unbLabel m) :
    ∃ (t h1 : Nat), es[t]? = some (Entry.st (LFact.user (Fact.PCR x)) : Entry Fact Action) ∧
      h1 < a ∧ m.WellFormed (trP.prefix h1) ∧ m.usage trP = secUsage x := by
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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, Alice1, Alice2, Alice3,
    CreateLockedKey] at hact; done)
  simp [PCR_Unbind] at hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [PCR_Unbind] using this
  match hs, hln with
  | [h0, h1, h2], _ =>
    obtain ⟨-, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [PCR_Unbind]))
    obtain ⟨-, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [PCR_Unbind]))
    obtain ⟨hlt2, hf2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [PCR_Unbind]))
    simp only [PCR_Unbind, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf1 hf2 hlt2
    have hkt : keyTab σ.sk σ.x trP ∧ σ.x.Invariant trP := stored_es hinv hes hf1
    have hk := hkt.1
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
      · refine ⟨h0, h2, hf0, hlt2, hmw, ?_⟩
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

/-- **`Secret_and_Denied_exclusive`**, proven with Bob DyLean's methodology: if Alice accepted a quote
    of `h(h('pcr0', n), 'deny')` for her secret `s` and the attacker knows `s`, then the TPM read the
    PCR value `h(h('pcr0', n), 'deny')`, and unbound `s` in the PCR value of Alice's key,
    `h(h('pcr0', n), 'obtain')`. One of these PCR values extends the other, so they are equal. -/
theorem Secret_and_Denied_exclusive_proof : Secret_and_Denied_exclusive := by
  rintro tr h hlin hres ⟨s, i, j, k, -, hj, hk⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes ▸ hlin)
  have hres' : PCR_Init_unique (build es) := by rw [← hes]; exact hres.1
  -- `Denied(s)`: Alice's last step
  have hj' := hj
  rw [hes] at hj'
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj'
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hreach hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [PCR_Init, PCR_Extend, PCR_CertKey, PCR_Quote, PCR_Unbind, Alice1, Alice2,
    CreateLockedKey] at hact; done)
  simp only [Alice3, List.mem_singleton, Action.Denied.injEq] at hact
  subst hact
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Alice3] using this
  match hs, hln with
  | [t2, ta, tq], _ =>
    obtain ⟨-, hf2⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [Alice3]))
    obtain ⟨-, hfa⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [Alice3]))
    obtain ⟨-, hfq⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [Alice3]))
    simp only [Alice3, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf2 hfa hfq
    -- Alice's secret: created just before `Alice2(n, s)` is stored at `t2`
    obtain ⟨p2, hs2, ht2⟩ := alice2_origin hreach hf2
    have h2 := stored_inv hinv (i := t2) (f := LFact.user (Fact.Alice2 σ.n σ.s))
      (by rw [hes, at?_build_st trace_disjoint es t2, hf2]; rfl)
    obtain ⟨hsi, hsl, hsu⟩ : σ.s.Invariant (trP.prefix t2) ∧ σ.s.label (trP.prefix t2) = unbLabel σ.s ∧
      σ.s.HasUsage (secUsage (lockO σ.n)) (trP.prefix t2) := h2
    -- the quote: the TPM read `lockD n`
    have ha : aikInv σ.aik trP := stored_es hinv hes hfa
    have hq := stored_inv hinv (i := tq) (f := LFact.In sign(⟪pub "certpcr", lockD σ.n⟫, σ.aik))
      (by rw [hes, at?_build_st trace_disjoint es tq, hfq]; rfl)
    simp only [stateInv_In, esign] at hq
    have haki : σ.aik.Invariant (trP.prefix tq) := ((node_Invariant _ _ _).1 hq.1).1 σ.aik (by simp)
    have hakw := Bytes.wellFormed_of_invariant _ _ haki
    have hau : σ.aik.usage (trP.prefix tq) = aikUsage := by
      rw [Bytes.usage.mono σ.aik _ _ (Trace.prefix_le trP tq) hakw]
      exact secret_usage ha.2.1 ha.2.2
    obtain ⟨tD, htD⟩ : ∃ t : Nat, es[t]? = some (Entry.st (LFact.user (Fact.PCR (lockD σ.n))) : Entry Fact Action) := by
      rcases sign_inv hq with hsg | hpub
      · rw [hau] at hsg
        obtain ⟨jr, hjr⟩ := (hsg rfl).2 _ rfl
        have hjr' := actionAt_later (prefix_erase_le trP tq) hjr
        rw [hes] at hjr'
        exact read_token hreach hjr'
      · have := hpub.2
        rw [Bytes.label.mono σ.aik _ _ (Trace.prefix_le trP tq) hakw, ha.2.1] at this
        exact (secret_not_pub this).elim
    -- the first unbinding of `s`: in the PCR value `lockO n`
    have hsw := Bytes.wellFormed_of_invariant _ _ hsi
    have hlab : σ.s.label trP = unbLabel σ.s := by rw [← label_trP hsw]; exact hsl
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hlab] at hkc
    have hex : ∃ a, ∃ x' sk', ActionAt trP.erase a (LAction.user (Action.PCR_Unbind x' sk' σ.s)) := hkc
    obtain ⟨a, ⟨x', sk', hua⟩, hmin⟩ := exists_min hex
    obtain ⟨tO, h1, htO, hlt, hwf, hus⟩ := first_unbind hinv hes hreach hua hmin hlab
    rcases hsu with hu | hc
    · have hu' : σ.s.usage trP = secUsage (lockO σ.n) := by
        rw [← Bytes.usage.mono σ.s _ _ (Trace.prefix_le trP t2) hsw]; exact hu
      obtain rfl := secUsage_inj (hu'.symm.trans hus)
      rcases Nat.le_total tO tD with hOD | hDO
      · exact pub_ne (by decide) (depth2 (ext_chain hreach hl hres' tD tO htO htD hOD))
      · exact pub_ne (by decide) (depth2 (ext_chain hreach hl hres' tO tD htD htO hDO))
    · -- unbound before `Alice2(n, s)` was stored, just after `s` was created: impossible
      have hc' := corrupt_of_canFlow hc
      rw [hsl, Trace.erase_prefix] at hc'
      obtain ⟨a', x'', sk'', ha'⟩ := hc'
      obtain ⟨hai, ha''⟩ := actionAt_prefix ha'
      have hale : a ≤ a' := Nat.le_of_not_lt (fun h => hmin a' h ⟨x'', sk'', ha''⟩)
      rw [hs2] at hwf
      have := freshAt_wellFormed hwf
      simp only [Trace.length_prefix] at this
      omega

end TPM_Envelope
