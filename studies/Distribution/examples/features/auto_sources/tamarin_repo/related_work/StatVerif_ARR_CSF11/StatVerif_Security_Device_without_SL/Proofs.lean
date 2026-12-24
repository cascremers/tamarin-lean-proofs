/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device.spthy` without its sources lemma.
  Tamarin does not decide `secrecy` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): the lemma `secrecy` of
  `examples/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device.spthy` (and its copy under
  `features/auto-sources`), proven with Bob DyLean's methodology, without hypotheses.

  A device key `sk` is secret, with a usage that names it. Alice's secrets `x`, `y` are corrupt once
  `Access` of them is logged, and their usages name Alice's device key, as the left and the right
  component. The encryption predicate of a device key: an encrypted pair has such components.
  A device outputs a component after logging `Access` of it, so the component is publishable.

  If the attacker knows both `x` and `y`, both were accessed. At the first access of `x`, the
  ciphertext was Alice's (otherwise `x` was publishable, so accessed, before), so `x` was its left
  component: the access was a left one, on a device configured `'left'` whose key is Alice's; the
  first access of `y` likewise was a right one on a device with Alice's key configured `'right'`.
  A device is configured once (it consumes the linear `UnconfiguredDevice` of its fresh key), so
  `'left' = 'right'`. The steps are inspected through the entries of the trace (`stored_inv`).
-/
import Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace StatVerif_Security_Device

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

def devUsage (k : Bytes) : Usage := { type := "SVDevice", tag := "", data := some k }
def xUsage (p : Bytes) : Usage := { type := "SVLeft", tag := "", data := some p }
def yUsage (p : Bytes) : Usage := { type := "SVRight", tag := "", data := some p }

theorem devUsage_inj {a b : Bytes} (h : devUsage a = devUsage b) : a = b := by
  simp only [devUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem xUsage_inj {a b : Bytes} (h : xUsage a = xUsage b) : a = b := by
  simp only [xUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem yUsage_inj {a b : Bytes} (h : yUsage a = yUsage b) : a = b := by
  simp only [yUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem xUsage_ne_yUsage {a b : Bytes} (h : xUsage a = yUsage b) : False := by simp [xUsage, yUsage] at h

/-- Corrupt once `Access(x)` is logged. -/
def accLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Access x))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred u m tr := ∀ k, u = devUsage k → ∀ x y, m = ⟪x, y⟫ →
    x.WellFormed tr ∧ y.WellFormed tr ∧ x.label tr = accLabel x ∧ x.HasUsage (xUsage pk(k)) tr ∧
    y.label tr = accLabel y ∧ y.HasUsage (yUsage pk(k)) tr
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h k hk x y hm
    obtain ⟨hx, hy, hlx, hux, hly, huy⟩ := h k hk x y hm
    exact ⟨Bytes.WellFormed.mono x tr1 tr2 hle hx, Bytes.WellFormed.mono y tr1 tr2 hle hy,
      by rw [← Bytes.label.mono x tr1 tr2 hle hx]; exact hlx, Bytes.HasUsage.mono x _ tr1 tr2 hx hle hux,
      by rw [← Bytes.label.mono y tr1 tr2 hle hy]; exact hly, Bytes.HasUsage.mono y _ tr1 tr2 hy hle huy⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A device key: secret, with the usage that names it. -/
def keyDev (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (devUsage k) tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .UnconfiguredDevice k => keyDev k tr
    | .DevicePublicKey p => ∃ k, p = pk(k) ∧ keyDev k tr
    | .ConfiguredDevice k _ => keyDev k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | UnconfiguredDevice k => exact lift3 hle h
    | DevicePublicKey p => obtain ⟨k, hp, hk⟩ := h; exact ⟨k, hp, lift3 hle hk⟩
    | ConfiguredDevice k c => exact lift3 hle h

/-- Alice's secrets: labels and usages that name her device key. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Exclusive x y => x = freshAt (tr.length - 2) ∧ y = freshAt (tr.length - 1) ∧
        x.Invariant tr ∧ y.Invariant tr ∧ x.label tr = accLabel x ∧ y.label tr = accLabel y ∧
        ∃ p, x.HasUsage (xUsage p) tr ∧ y.HasUsage (yUsage p) tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [epk, epk] at h; simpa using (node_inj h).2

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- A device key's usage. -/
theorem keyDev_usage {k : Bytes} {tr : ProofTrace} (h : keyDev k tr) : k.usage tr = devUsage k := by
  rcases h.2.2 with hu | hu
  · exact hu
  · rw [h.2.1] at hu; exact (secret_not_pub hu).elim

/-! ## The rules keep the invariant -/

theorem newDevice_ok : RuleInvU NewDevice (fun _ _ => (fun _ => Label.secret, fun v => devUsage v)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, NewDevice, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [NewDevice, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨_, rfl, h0⟩
  · intro o ho
    simp only [NewDevice, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

/-- The labels and usages of Alice's secrets. -/
def aliceL (key : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  (fun v => accLabel v, if i = 0 then xUsage key else yUsage key)

theorem alice_ok : RuleInvF Alice (fun σ i => aliceL σ.key i) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.DevicePublicKey σ.key))) (by simp [Alice])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨k, hkey, hk⟩ := h1
  have hx : fr[0].Invariant tr ∧ fr[0].label tr = accLabel fr[0] ∧ fr[0].HasUsage (xUsage σ.key) tr := hfr 0 (by decide)
  have hy : fr[1].Invariant tr ∧ fr[1].label tr = accLabel fr[1] ∧ fr[1].HasUsage (yUsage σ.key) tr := hfr 1 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 2) := (hfresh 0 (by decide)).2
  have hy1 : fr[1] = freshAt (tr.length - 1) := by
    have := (hfresh 1 (by decide)).2
    have hl := freshAt_wellFormed (this ▸ Bytes.wellFormed_of_invariant _ _ hy.1)
    have hn : Alice.nFresh = 2 := rfl
    rw [this]; congr 1; omega
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hy1 ▸ Bytes.wellFormed_of_invariant _ _ hy.1)
  have hlen0 : tr.length - 2 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hx.1)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Alice, List.mem_singleton] at ha
    subst ha
    exact ⟨hx0, hy1, hx.1, hy.1, hx.2.1, hy.2.1, σ.key, hx.2.2, hy.2.2⟩
  have hx' := lift3 hle hx
  have hy' := lift3 hle hy
  have hk' := lift3 hle hk
  have hm : ⟪fr[0], fr[1]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by simp [hx'.1, hy'.1])
  refine ⟨by simp [Alice], ?_⟩
  intro o ho
  simp only [Alice, List.mem_singleton] at ho
  subst ho
  rw [hkey, epk, eaenc]
  refine aenc_publishable hm hk'.1 (Bytes.wellFormed_of_invariant _ _ hk'.1) (.inl ⟨?_, ?_⟩)
  · rw [hk'.2.1]; exact fun _ _ h => (Label.not_isCorrupt_secret _ h).elim
  · intro k' hk'' x y he
    rw [keyDev_usage hk'] at hk''
    obtain rfl := devUsage_inj hk''
    obtain ⟨rfl, rfl⟩ := pair_inj' he
    rw [← hkey]
    exact ⟨Bytes.wellFormed_of_invariant _ _ hx'.1, Bytes.wellFormed_of_invariant _ _ hy'.1, hx'.2.1,
      hx'.2.2, hy'.2.1, hy'.2.2⟩⟩

theorem configure_ok : RuleInv ConfigureDevice (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.UnconfiguredDevice σ.sk))) (by simp [ConfigureDevice])
  simp only [Prem.fact, stateInv_user] at h
  have h : keyDev σ.sk tr := h
  refine ⟨by simp [eventInv_mkInstance, ConfigureDevice], fun tr' hle _ _ => ⟨?_, by simp [ConfigureDevice]⟩⟩
  intro c hc
  simp only [ConfigureDevice, List.mem_singleton] at hc
  subst hc
  exact lift3 hle h⟩

/-- A device's output: the component of a ciphertext under its key, publishable once accessed. -/
theorem use_ok_core {tr tr' : ProofTrace} (hle : tr ≤ tr') {sk x y m : Bytes} (hk : keyDev sk tr)
    (hmsg : aenc(⟪x, y⟫, pk(sk)).Publishable tr)
    (hm : m = x ∨ m = y) (hacc : ActionAt tr'.erase tr.length (LAction.user (Action.Access m))) :
    m.Publishable tr' := by
  rw [eaenc, epk] at hmsg
  obtain ⟨hti, henc⟩ := aenc_inv hmsg
  have hmi : m.Invariant tr := by
    rcases hm with rfl | rfl
    · exact tuple_args_Invariant sig_known rfl hti _ (by simp)
    · exact tuple_args_Invariant sig_known rfl hti _ (by simp)
  rcases henc with ⟨-, hp⟩ | hpub
  · rw [keyDev_usage hk] at hp
    obtain ⟨-, -, hlx, -, hly, -⟩ := hp sk rfl x y rfl
    have hl : m.label tr = accLabel m := by
      rcases hm with rfl | rfl
      · exact hlx
      · exact hly
    refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hmi, ?_⟩
    rw [← Bytes.label.mono m tr tr' hle (Bytes.wellFormed_of_invariant _ _ hmi), hl]
    exact fun trL hL _ => ⟨tr.length, actionAt_later hL hacc⟩
  · have := tuple_args_publishable sig_known rfl hpub (by simp)
    rcases hm with rfl | rfl
    · exact Bytes.Publishable.mono_fast _ tr tr' hle (this _ (by simp))
    · exact Bytes.Publishable.mono_fast _ tr tr' hle (this _ (by simp))

theorem useLeft_ok : RuleInvF UseLeftDevice (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.ConfiguredDevice σ.sk (pub "left")))) (by simp [UseLeftDevice])
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.x, σ.y⟫, pk(σ.sk))))
    (by simp [UseLeftDevice])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, UseLeftDevice, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [UseLeftDevice], ?_⟩⟩
  intro o ho
  simp only [UseLeftDevice, List.mem_singleton] at ho
  subst ho
  exact use_ok_core hle h1 h2 (.inl rfl) (actionAt_of_loggedAt hlog (by simp [UseLeftDevice]))⟩

theorem useRight_ok : RuleInvF UseRightDevice (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.ConfiguredDevice σ.sk (pub "right")))) (by simp [UseRightDevice])
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.x, σ.y⟫, pk(σ.sk))))
    (by simp [UseRightDevice])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, UseRightDevice, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [UseRightDevice], ?_⟩⟩
  intro o ho
  simp only [UseRightDevice, List.mem_singleton] at ho
  subst ho
  exact use_ok_core hle h1 h2 (.inr rfl) (actionAt_of_loggedAt hlog (by simp [UseRightDevice]))⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, newDevice_ok⟩
  · exact ⟨_, alice_ok.toU⟩
  · exact ⟨_, configure_ok.toU⟩
  · exact ⟨_, useLeft_ok.toU⟩
  · exact ⟨_, useRight_ok.toU⟩

/-! ## The steps behind the accesses and configurations -/

section

variable {es : List (Entry Fact Action)}

/-- A stored `UnconfiguredDevice(sk)`: from the `NewDevice` step whose fresh value is `sk`. -/
theorem unconf_origin (hes : ReachableE rules es) {t : Nat} {sk : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.UnconfiguredDevice sk)))) :
    ∃ p, sk = freshValue (p + 0) 32 ∧ t = p + NewDevice.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Alice, ConfigureDevice, UseLeftDevice, UseRightDevice] at hm; done)
  simp only [NewDevice, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.UnconfiguredDevice.injEq] at hf
    exact ⟨pre.length, by (rw [← hf]; try dsimp only [NewDevice.sk]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  | 1, _ => simp at hf

/-- A stored `ConfiguredDevice(sk, c)`: from a `ConfigureDevice` step, which consumed the
    `UnconfiguredDevice(sk)` stored at `h0` (its first linear handle). -/
theorem conf_origin (hes : ReachableE rules es) {t : Nat} {sk c : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.ConfiguredDevice sk c)))) :
    ∃ (ri : RuleInstance Action) (e h0 : Nat), es[e]? = some (.ev ri) ∧ ri.linear[0]? = some h0 ∧
      es[h0]? = some (.st (.user (Fact.UnconfiguredDevice sk))) ∧ t = e + 1 := by
  obtain ⟨pre, r, σ, hs, cc, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [NewDevice, Alice, UseLeftDevice, UseRightDevice] at hm; done)
  simp only [ConfigureDevice, List.length_cons, List.length_nil] at hc hf
  match cc, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.ConfiguredDevice.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ConfigureDevice] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [ConfigureDevice]))).2
      simp only [ConfigureDevice, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hf0
      exact ⟨_, pre.length + ConfigureDevice.nFresh, h0, hstep.event,
        by simp [Rule.instAt, mkInstance, ConfigureDevice, Prem.isLinear], hf0, rfl⟩

/-- **A device is configured once**: not both `'left'` and `'right'`. -/
theorem config_unique (hes : ReachableE rules es) (hl : LinearE es) {t t' : Nat} {sk : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.ConfiguredDevice sk (pub "left")))))
    (ht' : es[t']? = some (.st (.user (Fact.ConfiguredDevice sk (pub "right"))))) : False := by
  obtain ⟨ri, e, h0, hri, hli, hu, rfl⟩ := conf_origin hes ht
  obtain ⟨ri', e', h0', hri', hli', hu', rfl⟩ := conf_origin hes ht'
  obtain ⟨p, hp, rfl⟩ := unconf_origin hes hu
  obtain ⟨p', hp', rfl⟩ := unconf_origin hes hu'
  have hpp := (freshValue_inj₂ (hp.symm.trans hp')).1
  have hk : p + NewDevice.nFresh + 1 + 0 = p' + NewDevice.nFresh + 1 + 0 := by omega
  rw [hk] at hli
  obtain rfl := (hl _ _ 0 0 _ ri ri' hri hri' hli hli').1
  rw [ht] at ht'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.ConfiguredDevice.injEq] at ht'
  exact pub_ne (by decide) ht'.2

end

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

theorem stored_es_entry {es : List (Entry Fact Action)} {k : Nat} {f : Fact} (hk : es[k]? = some (.st (.user f))) :
    es[k]? = some (.st (.user f)) := hk

/-- The first access of a value labelled `accLabel`: a left access on a device configured `'left'`,
    whose key is in the value's usage as the left component, or a right one. -/
theorem first_access {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : trP.erase = build es) (hreach : ReachableE rules es) {m : Bytes} {a : Nat}
    (ha : ActionAt trP.erase a (LAction.user (Action.Access m)))
    (hmin : ∀ a', a' < a → ¬ ActionAt trP.erase a' (LAction.user (Action.Access m)))
    (hlab : m.label trP = accLabel m) :
    ∃ (sk c : Bytes) (t h1 : Nat), es[t]? = some (Entry.st (LFact.user (Fact.ConfiguredDevice sk c)) : Entry Fact Action) ∧ h1 < a ∧
      m.WellFormed (trP.prefix h1) ∧
      ((c = pub "left" ∧ m.usage trP = xUsage pk(sk)) ∨
       (c = pub "right" ∧ m.usage trP = yUsage pk(sk))) := by
  have ha' := ha
  rw [hes] at ha'
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 ha'
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hreach hri hmem
  -- a value publishable before `a` was accessed before `a`
  have early : ∀ h1, h1 < pre.length + r.nFresh → m.WellFormed (trP.prefix h1) →
      (m.label (trP.prefix h1)).CanFlow Label.pub (trP.prefix h1).erase → False := by
    intro h1 hlt hwf hc
    have hc' := corrupt_of_canFlow hc
    rw [label_trP hwf, hlab, Trace.erase_prefix] at hc'
    obtain ⟨a', ha'⟩ := hc'
    obtain ⟨hlt', ha''⟩ := actionAt_prefix ha'
    exact hmin a' (by omega) ha''
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [NewDevice, Alice, ConfigureDevice] at hact; done)
  all_goals
    have hln : hs.length = 2 := by
      have := hstep.checks.1; first | simpa [UseLeftDevice] using this | simpa [UseRightDevice] using this
  · simp only [UseLeftDevice, List.mem_singleton, Action.Access.injEq] at hact
    subst hact
    match hs, hln with
    | [h0, h1], _ =>
      obtain ⟨-, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [UseLeftDevice]))
      obtain ⟨hlt1, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [UseLeftDevice]))
      simp only [UseLeftDevice, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf0 hf1 hlt1
      have hk : keyDev σ.sk trP := stored_es hinv hes hf0
      have hmsg := stored_inv hinv (i := h1) (f := LFact.In aenc(⟪σ.x, σ.y⟫, pk(σ.sk)))
        (by rw [hes, at?_build_st trace_disjoint es h1, hf1]; rfl)
      simp only [stateInv_In, eaenc, epk] at hmsg
      obtain ⟨hti, henc⟩ := aenc_inv hmsg
      have hxi := tuple_args_Invariant sig_known rfl hti σ.x (by simp)
      have hxw := Bytes.wellFormed_of_invariant _ _ hxi
      rcases henc with ⟨-, hp⟩ | hpub
      · -- the key's usage on the prefix
        have hski : σ.sk.Invariant (trP.prefix h1) := by
          have := ((node_Invariant _ _ _).1 hmsg.1).1 (node "pk" [σ.sk]) (by simp)
          exact ((node_Invariant _ _ _).1 this).1 σ.sk (by simp)
        have hu : σ.sk.usage (trP.prefix h1) = devUsage σ.sk := by
          rw [Bytes.usage.mono σ.sk _ _ (Trace.prefix_le trP h1) (Bytes.wellFormed_of_invariant _ _ hski)]
          exact keyDev_usage hk
        rw [hu] at hp
        obtain ⟨-, -, -, hxu, -, -⟩ := hp σ.sk rfl σ.x σ.y rfl
        rcases hxu with hxu | hxc
        · refine ⟨σ.sk, pub "left", h0, h1, stored_es_entry hf0, hlt1, hxw, .inl ⟨rfl, ?_⟩⟩
          rw [← Bytes.usage.mono σ.x _ _ (Trace.prefix_le trP h1) hxw]; exact hxu
        · exact (early h1 hlt1 hxw hxc).elim
      · exact (early h1 hlt1 hxw (tuple_args_publishable sig_known rfl hpub (by simp) σ.x (by simp)).2).elim
  · simp only [UseRightDevice, List.mem_singleton, Action.Access.injEq] at hact
    subst hact
    match hs, hln with
    | [h0, h1], _ =>
      obtain ⟨-, hf0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [UseRightDevice]))
      obtain ⟨hlt1, hf1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [UseRightDevice]))
      simp only [UseRightDevice, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hf0 hf1 hlt1
      have hk : keyDev σ.sk trP := stored_es hinv hes hf0
      have hmsg := stored_inv hinv (i := h1) (f := LFact.In aenc(⟪σ.x, σ.y⟫, pk(σ.sk)))
        (by rw [hes, at?_build_st trace_disjoint es h1, hf1]; rfl)
      simp only [stateInv_In, eaenc, epk] at hmsg
      obtain ⟨hti, henc⟩ := aenc_inv hmsg
      have hyi := tuple_args_Invariant sig_known rfl hti σ.y (by simp)
      have hyw := Bytes.wellFormed_of_invariant _ _ hyi
      rcases henc with ⟨-, hp⟩ | hpub
      · have hski : σ.sk.Invariant (trP.prefix h1) := by
          have := ((node_Invariant _ _ _).1 hmsg.1).1 (node "pk" [σ.sk]) (by simp)
          exact ((node_Invariant _ _ _).1 this).1 σ.sk (by simp)
        have hu : σ.sk.usage (trP.prefix h1) = devUsage σ.sk := by
          rw [Bytes.usage.mono σ.sk _ _ (Trace.prefix_le trP h1) (Bytes.wellFormed_of_invariant _ _ hski)]
          exact keyDev_usage hk
        rw [hu] at hp
        obtain ⟨-, -, -, -, -, hyu⟩ := hp σ.sk rfl σ.x σ.y rfl
        rcases hyu with hyu | hyc
        · refine ⟨σ.sk, pub "right", h0, h1, stored_es_entry hf0, hlt1, hyw, .inr ⟨rfl, ?_⟩⟩
          rw [← Bytes.usage.mono σ.y _ _ (Trace.prefix_le trP h1) hyw]; exact hyu
        · exact (early h1 hlt1 hyw hyc).elim
      · exact (early h1 hlt1 hyw (tuple_args_publishable sig_known rfl hpub (by simp) σ.y (by simp)).2).elim

/-- A least element of a nonempty set of naturals. -/
theorem exists_min {P : Nat → Prop} : (∃ n, P n) → ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hpm⟩ := h; exact ih m hm hpm
    · exact ⟨n, hn, fun m hm hpm => h ⟨m, hm, hpm⟩⟩

/-- **`secrecy`**, proven with Bob DyLean's methodology: if both of Alice's secrets were known, the
    first access of `x` was a left one and the first access of `y` a right one, on devices with
    Alice's key, so one device was configured both `'left'` and `'right'`. -/
theorem secrecy_proof : secrecy := by
  rintro tr h hlin _ ⟨x, y, i, k1, k2, hi, hk1, hk2⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨es, hes, hreach⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes ▸ hlin)
  obtain ⟨ri, hri, -, hx0, hy1, hxi, hyi, hlx, hly, p, hux, huy⟩ := act_inv hinv hi
  have hil : (trP.prefix i).length = i := by
    have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
    rw [Trace.length_erase] at this
    simp only [Trace.length_prefix]; omega
  rw [hil] at hx0 hy1
  -- one secret: its first access names the device's configuration and Alice's key
  have side : ∀ (m : Bytes) (u : Bytes → Usage), m.Invariant (trP.prefix i) → m.label (trP.prefix i) = accLabel m →
      m.HasUsage (u p) (trP.prefix i) → (m = freshAt (i - 2) ∨ m = freshAt (i - 1)) →
      (∃ k, ActionAt trP.erase k (LAction.K m : LAction Action)) →
      ∃ (sk c : Bytes) (t : Nat), es[t]? = some (Entry.st (LFact.user (Fact.ConfiguredDevice sk c)) : Entry Fact Action) ∧
        ((c = pub "left" ∧ u p = xUsage pk(sk)) ∨ (c = pub "right" ∧ u p = yUsage pk(sk))) := by
    intro m u hmi hml hmu hmf ⟨k, hk⟩
    have hmw := Bytes.wellFormed_of_invariant _ _ hmi
    have hlab : m.label trP = accLabel m := by rw [← label_trP hmw]; exact hml
    obtain ⟨hki, hkc⟩ := known_corrupt hinv hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hlab] at hkc
    have hex : ∃ a, ActionAt trP.erase a (LAction.user (Action.Access m)) := hkc
    obtain ⟨a, ha, hmin⟩ := exists_min hex
    obtain ⟨sk, c, t, h1, ht, hlt, hwf, hcase⟩ := first_access hinv hes hreach ha hmin hlab
    rcases hmu with hu | hc
    · have hu' : m.usage trP = u p := by
        rw [← Bytes.usage.mono m _ _ (Trace.prefix_le trP i) hmw]; exact hu
      refine ⟨sk, c, t, ht, ?_⟩
      rcases hcase with ⟨hc, hm⟩ | ⟨hc, hm⟩
      · exact .inl ⟨hc, hu'.symm.trans hm⟩
      · exact .inr ⟨hc, hu'.symm.trans hm⟩
    · -- accessed before Alice's step: the first access is before `i`, but `m` was well-formed before it
      exfalso
      have hc' := corrupt_of_canFlow hc
      rw [hml, Trace.erase_prefix] at hc'
      obtain ⟨a', ha'⟩ := hc'
      obtain ⟨hai, ha''⟩ := actionAt_prefix ha'
      have hale : a ≤ a' := Nat.le_of_not_lt (fun h => hmin a' h ha'')
      have hal : a' < trP.length := by
        obtain ⟨r', hr', -⟩ := ha''
        have := Trace.lt_length_of_eventLoggedAt _ _ _ hr'
        rwa [Trace.length_erase] at this
      rcases hmf with rfl | rfl
      · have := freshAt_wellFormed hwf
        simp only [Trace.length_prefix] at this
        omega
      · have := freshAt_wellFormed hwf
        simp only [Trace.length_prefix] at this
        omega
  obtain ⟨sk1, c1, t1, ht1, hc1⟩ := side x xUsage hxi hlx hux (.inl hx0) ⟨k1, hk1⟩
  obtain ⟨sk2, c2, t2, ht2, hc2⟩ := side y yUsage hyi hly huy (.inr hy1) ⟨k2, hk2⟩
  rcases hc1 with ⟨rfl, h1⟩ | ⟨-, h1⟩
  · rcases hc2 with ⟨-, h2⟩ | ⟨rfl, h2⟩
    · exact xUsage_ne_yUsage h2.symm
    · have e1 := xUsage_inj h1
      have e2 := yUsage_inj h2
      obtain rfl := pk_inj (e1.symm.trans e2)
      exact config_unique hreach hl ht1 ht2
  · exact xUsage_ne_yUsage h1

end StatVerif_Security_Device
