/-
  Design document §16 (D57): `Accept_Secret` of `manual/code/example.spthy` (Diffie-Hellman
  with a MAC under a shared private key), the same theory `ex1` as `examples/cav13/DH_example.spthy`
  (`Distribution/manual/code/example/Proofs.lean`, from which this proof is copied), proven with Bob DyLean's methodology, without hypotheses.

  The labels, usages and predicates:
  * the private constant `shk` has the protocol's label for private symbols: corrupt once
    `Reveal()` is logged;
  * `mac` is declared a MAC (`#tamarin_proof_traces roles`): public, and its invariant asks the
    MAC predicate or a publishable key; the MAC predicate: `<g^x, A, B>` with an honest exponent;
  * an exponent is secret, with usage `ekUsage`.
  The key `Y^x` of `Step2` is `g^(y*x)` for two honest exponents, which may be the same (a
  session that accepts its own message): counted with multiplicity, all occurrences but one of
  secret atoms are never corrupt, so the key is secret; or the MAC was made with a revealed
  `shk`, i.e. `Reveal()` was logged before. The base `g` is a public constant, not a name, so
  computing `g^x` needs no hypothesis.
-/
import Distribution.manual.code.example.ManualExample
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace ex1

#tamarin_proof_traces roles [("mac", Tamarin.Role.mac)]

/-! ## Labels, usages and the messages -/

/-- The label of `shk`: corrupt once `Reveal()` is logged. -/
def revealLabel : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user Action.Reveal)
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ekUsage : Usage := { type := "DHExampleEk", tag := "", data := none }

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- An honest exponent: secret, with usage `ekUsage`. -/
def ephOk (x : Bytes) (tr : ProofTrace) : Prop :=
  x.WellFormed tr ∧ x.label tr = Label.secret ∧ x.HasUsage ekUsage tr

/-- What an honest party MACs: `<g^x, A, B>` with an honest exponent `x`. -/
def macForm (m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ x A B, m = ⟪g() ^ₜ x, A, B⟫ ∧ ephOk x tr

end Forms

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred _ m tr := macForm m tr
  privLabel _ _ := revealLabel

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle ⟨x, A, B, he, hw, hl, hu⟩
    exact ⟨x, A, B, he, Bytes.WellFormed.mono _ _ _ hle hw,
      by rw [← Bytes.label.mono x tr1 tr2 hle hw]; exact hl, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Step1 _ _ _ x => x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage ekUsage tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Step1 tid A B x => exact lift3 hle h

/-- An accepted key is secret, unless `shk` was revealed. -/
def keyInv (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ (k.label tr = Label.secret ∨ revealLabel.IsCorrupt tr.erase)

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Accept _ k => keyInv k tr
    | .Reveal => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

theorem eg : g() = node "g" [] := app_free sig_known rfl (by decide)
theorem em (xs : List Bytes) : app sig "mac" xs = node "mac" xs := app_free sig_known rfl (by decide)
theorem es : shk() = node "shk" [] := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem mac_role : AppRoles.role "mac" = some .mac := rfl
theorem mac_nr : "mac" ∉ reserved := by decide
theorem shk_nr : "shk" ∉ reserved := by decide
theorem shk_role : AppRoles.role "shk" = none := by decide
theorem shk_priv : AppRoles.priv "shk" = true := by decide

theorem ek_ne : ekUsage ≠ Usage.nothing := by simp [ekUsage, Usage.nothing]

theorem ephOk_usage {x : Bytes} {tr : ProofTrace} (h : ephOk x tr) : x.usage tr = ekUsage := by
  rcases h.2.2 with h' | h'
  · exact h'
  · rw [h.2.1] at h'; exact (secret_not_pub h').elim

theorem gx_eq {x : Bytes} (hx : x.view? AppF = none) :
    g() ^ₜ x = node "exp" [node "g" [], x] := by
  rw [eg, ex]; exact mkExp_node (by decide) (by decide) (ne_one_of_view hx)

theorem g_publishable (tr : ProofTrace) : (node "g" []).Publishable tr := node_publishable (by simp)

theorem gx_publishable {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr) (hxv : x.view? AppF = none) :
    (g() ^ₜ x).Publishable tr := by
  rw [gx_eq hxv]
  exact exp_atom_publishable (g_publishable tr) hxi (dhFactors_of_none hxv)

/-- **The key of two honest exponents is secret**, also when they are the same: `(g^y)^x` is
    `g^(y*x)`, and all occurrences of `x` and `y` but one leave a secret one. -/
theorem honest_key {x y : Bytes} {tr : ProofTrace} (hx : ephOk x tr) (hy : ephOk y tr)
    (hxi : x.Invariant tr) (hyi : (g() ^ₜ y).Invariant tr) :
    keyInv ((g() ^ₜ y) ^ₜ x) tr := by
  have hxv := view_of_usage (ephOk_usage hx) ek_ne
  have hyv := view_of_usage (ephOk_usage hy) ek_ne
  rw [gx_eq hyv] at hyi ⊢
  have hyi' := (exp_Invariant.1 hyi).2
  obtain ⟨a, b, hm, hab⟩ : ∃ a b, mkMult [y, x] = node "mult" [a, b] ∧ ((a = y ∧ b = x) ∨ (a = x ∧ b = y)) := by
    by_cases hne : y = x
    · subst hne; exact ⟨y, y, mkMult_same hyv, .inl ⟨rfl, rfl⟩⟩
    · exact mkMult_two hxv hyv hne
  rw [ex, mkExp_exp (ne_one_of_view hxv) (by rw [hm]; exact node_ne_one_of (by decide))]
  refine ⟨exp_Invariant.2 ⟨(g_publishable tr).1, mkMult_Invariant ?_⟩, .inl ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hyi'
    · exact hxi
  · exact exp_mult_secret (fw_mkMult2 y x) (dhFactors_of_none hyv) (dhFactors_of_none hxv) hy.2.1 hx.2.1

/-! ## The rules keep the invariant -/

theorem step1_ok : RuleInv Step1
    (fun _ i => if i = 1 then (fun _ => Label.secret, ekUsage) else (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  obtain ⟨hA, hB⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, Step1], ?_⟩
  intro tr' hle _ _
  obtain ⟨hxi, hxl, hxu⟩ := lift3 hle (hfr 1 (by decide))
  have hxl' : fr[1].label tr' = Label.secret := by simpa using hxl
  have hxu' : fr[1].HasUsage ekUsage tr' := by simpa using hxu
  have hx : ephOk fr[1] tr' := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl', hxu'⟩
  have hxv := view_of_usage (ephOk_usage hx) ek_ne
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Step1, List.mem_singleton] at hc
    subst hc
    exact ⟨hxi, hxl', hxu'⟩
  intro o ho
  simp only [Step1, List.mem_singleton] at ho
  subst ho
  have hgx := gx_publishable hxi hxv
  have hAp := isPub_publishable hA tr'
  have hBp := isPub_publishable hB tr'
  have hm : ⟪g() ^ₜ (fr[1]), σ.A, σ.B⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgx.1, hAp.1, hBp.1⟩)
  have hshk : (node "shk" []).Invariant tr' := node_Invariant_priv shk_nr shk_role shk_priv (by simp)
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hgx, ?_⟩
  rw [em, es]
  exact mac_publishable mac_role mac_nr hshk hm (.inl ⟨fr[1], σ.A, σ.B, rfl, hx⟩)⟩

theorem step2_ok : RuleInv Step2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Step1 σ.tid σ.A σ.B σ.x))) (by simp [Step2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hxi, hxl, hxu⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.Y,
    mac(shk(), ⟪σ.Y, σ.B, σ.A⟫)⟫)) (by simp [Step2])
  simp only [Prem.fact, stateInv_In, em, es] at h2
  have hargs := tuple_args_publishable sig_known rfl h2 (by simp)
  have hY := hargs σ.Y (by simp)
  have hmac := mac_inv mac_role mac_nr (hargs (node "mac" [node "shk" [], ⟪σ.Y, σ.B, σ.A⟫]) (by simp))
  have hx : ephOk σ.x tr := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl, hxu⟩
  have hkI : ((σ.Y) ^ₜ (σ.x)).Invariant tr := by rw [ex]; exact mkExp_Invariant hY.1 hxi
  have key : keyInv ((σ.Y) ^ₜ (σ.x)) tr := by
    rcases hmac with ⟨y, A', B', he, hy⟩ | hk
    · have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨hYe, -, -⟩ := this
      rw [hYe] at hY ⊢
      exact honest_key hx hy hxi hY.1
    · refine ⟨hkI, .inr ?_⟩
      have := hk.2
      rw [node_label_priv shk_nr shk_role shk_priv] at this
      exact corrupt_of_canFlow this
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Step2], by simp [Step2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Step2, List.mem_singleton] at ha
  subst ha
  exact key⟩

theorem reveal_ok : RuleInv RevealKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, RevealKey, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [RevealKey], ?_⟩
  intro m hm
  simp only [RevealKey, List.mem_singleton] at hm
  subst hm
  rw [es]
  refine ⟨node_Invariant_priv shk_nr shk_role shk_priv (by simp), ?_⟩
  rw [node_label_priv shk_nr shk_role shk_priv]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Reveal) (by simp [RevealKey])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl
  · exact ⟨_, step1_ok⟩
  · exact ⟨_, step2_ok⟩
  · exact ⟨_, reveal_ok⟩

/-! ## The lemma -/

/-- **`Accept_Secret`**, proven with Bob DyLean's methodology, without hypotheses: the invariant
    of `Accept(tid, key)` gives a secret key, which `K(key)` would make publishable, or a
    `Reveal()` before it. -/
theorem Accept_Secret_proof : Accept_Secret := by
  intro tr h _ _ i j tid key ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : keyInv key (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hki, hk⟩ := hev
  rcases hk with hs | ⟨l, hl⟩
  · exact (not_K_of_secret hinv hki hs hj).elim
  · rw [Trace.erase_prefix] at hl
    obtain ⟨hlt, hl'⟩ := actionAt_prefix hl
    exact ⟨l, hl', hlt⟩

end ex1
