/-
  Design document §16 (D70): the lemma `authentic` of `examples/loops/TESLA_Scheme1.spthy`, proven
  with Bob DyLean's methodology, without hypotheses.

  TESLA releases each MAC key after use. The labels follow the release: a sender key `k` is
  corrupt once `CommitExpired(f(k))` is logged (`expLabel`), a long-term key once `RevealLtk` is.
  The commitment `f` has no equations; the proof declares it a key derivation with a public label
  (`f(k)` is public while `k` is secret), and `MAC` (Tamarin's `MAC{m}k`) a MAC with its key last
  (`macR`). The usages tell the first key (`u1 S`, committed by the signature of `Sender0a`) from
  the later ones (`uN S`). The MAC predicate of a key of `S`: `S` logged `Sent(S, m)`, and `m`
  carries the honest commitment to `S`'s next key (as a pair for the first key, as a triple for
  later ones). A receiver's state records that the stored MAC, if it verifies under the stored
  commitment, is honest; or that `S`'s long-term key was revealed before the receiver's `Setup`,
  or that a commitment the receiver assumed unexpired had expired (a publishable key is corrupt,
  so its `CommitExpired` came before the receiver's `AssumeCommitNotExpired`).
-/
import Distribution.examples.loops.TESLA_Scheme1.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace TESLA_Scheme1

#tamarin_proof_traces roles [("MAC", Tamarin.Role.macR), ("f", Tamarin.Role.kdf)]

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `RevealLtk(A)` is logged. -/
def revLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.RevealLtk A))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- The label of a sender key `k`: corrupt once `CommitExpired(f(k))` is logged. -/
def expLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ e, ActionAt tr e (LAction.user (Action.CommitExpired f(k)))
  isCorrupt_mono _ _ hle := fun ⟨e, he⟩ => ⟨e, actionAt_later hle he⟩

def ltkUsage (A : Bytes) : Usage := { type := "TeslaLtk", tag := "", data := some A }
/-- The usage of the first key of the sender `S`. -/
def u1 (S : Bytes) : Usage := { type := "TeslaKey1", tag := "", data := some S }
/-- The usage of the later keys of the sender `S`. -/
def uN (S : Bytes) : Usage := { type := "TeslaKeyN", tag := "", data := some S }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem u1_inj {A B : Bytes} (h : u1 A = u1 B) : A = B := by
  simp only [u1, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem uN_inj {A B : Bytes} (h : uN A = uN B) : A = B := by
  simp only [uN, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h
theorem u1_ne_uN {A B : Bytes} (h : u1 A = uN B) : False := by
  simp [u1, uN] at h

/-- `S` logged `Sent(S, m)`. -/
def sentAt (S m : Bytes) (trL : ExecTrace) : Prop :=
  ∃ j, ActionAt trL j (LAction.user (Action.Sent S m))

theorem sentAt_later {S m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : sentAt S m tr1) : sentAt S m tr2 :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- `c = f(k)` for a sender key `k` with the usage `u`. -/
def honestW [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def] (u : Usage) (c : Bytes) (tr : ProofTrace) :
    Prop :=
  ∃ k, c = f(k) ∧ k.WellFormed tr ∧ k.label tr = expLabel k ∧ k.HasUsage u tr

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = ltkUsage A → ∀ c n, m = ⟪c, n⟫ → honestW (u1 A) c tr
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := ∀ S,
    (k.usage tr = u1 S → ∃ x c, m = ⟪x, c⟫ ∧ sentAt S m tr.erase ∧ honestW (uN S) c tr) ∧
    (k.usage tr = uN S → ∃ x c y, m = ⟪x, c, y⟫ ∧ sentAt S m tr.erase ∧ honestW (uN S) c tr)
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA c n hm
    obtain ⟨k, hc, hwf, hl, hu⟩ := h A hA c n hm
    exact ⟨k, hc, Bytes.WellFormed.mono k tr1 tr2 hle hwf,
      by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl, Bytes.HasUsage.mono k _ tr1 tr2 hwf hle hu⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 hk _ hle h S
    have he := Trace.erase.mono tr1 tr2 hle
    have hu : k.usage tr2 = k.usage tr1 := (Bytes.usage.mono k tr1 tr2 hle hk).symm
    have hW : ∀ c, honestW (uN S) c tr1 → honestW (uN S) c tr2 := by
      intro c ⟨k', hc, hwf, hl, hu'⟩
      exact ⟨k', hc, Bytes.WellFormed.mono k' tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono k' tr1 tr2 hle hwf]; exact hl, Bytes.HasUsage.mono k' _ tr1 tr2 hwf hle hu'⟩
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨x, c, hm, hs, hc⟩ := (h S).1 (hu ▸ h1)
      exact ⟨x, c, hm, sentAt_later he hs, hW c hc⟩
    · obtain ⟨x, c, y, hm, hs, hc⟩ := (h S).2 (hu ▸ h1)
      exact ⟨x, c, y, hm, sentAt_later he hs, hW c hc⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

theorem honestW_later {u : Usage} {c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : honestW u c tr1) :
    honestW u c tr2 := by
  obtain ⟨k, hc, hwf, hl, hu⟩ := h
  exact ⟨k, hc, Bytes.WellFormed.mono k tr1 tr2 hle hwf,
    by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl, Bytes.HasUsage.mono k u tr1 tr2 hwf hle hu⟩

/-- A key with the usage `u` and the label `L`. -/
def keyOf (u : Usage) (L : Label) (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = L ∧ k.HasUsage u tr

/-- `S`'s long-term key was revealed before the receiver's `Setup(rid)`. -/
def badSetup (rid S : Bytes) (trL : ExecTrace) : Prop :=
  ∃ s j, ActionAt trL s (LAction.user (Action.Setup rid)) ∧ ActionAt trL j (LAction.user (Action.RevealLtk S)) ∧ j < s

/-- A commitment that the receiver `rid` assumed unexpired had expired. -/
def badExp (rid : Bytes) (trL : ExecTrace) : Prop :=
  ∃ c ne e, ActionAt trL ne (LAction.user (Action.AssumeCommitNotExpired rid c)) ∧
    ActionAt trL e (LAction.user (Action.CommitExpired c)) ∧ e < ne

theorem badSetup_later {rid S : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : badSetup rid S tr1) :
    badSetup rid S tr2 :=
  let ⟨s, j, hs, hj, hlt⟩ := h; ⟨s, j, actionAt_later hle hs, actionAt_later hle hj, hlt⟩

theorem badExp_later {rid : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : badExp rid tr1) : badExp rid tr2 :=
  let ⟨c, ne, e, hne, he, hlt⟩ := h; ⟨c, ne, e, actionAt_later hle hne, actionAt_later hle he, hlt⟩

/-- A receiver's MAC, if it verifies under the stored commitment, is honest. -/
def macOk (rid S data mac ck ckNew : Bytes) (tr : ProofTrace) : Prop :=
  ∀ k0, mac = MAC(data, k0) → ck = f(k0) →
    (sentAt S data tr.erase ∧ honestW (uN S) ckNew tr) ∨ badExp rid tr.erase

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => keyOf (ltkUsage A) (revLabel A) l tr
    | .Pk A p => ∃ l, p = pk(l) ∧ keyOf (ltkUsage A) (revLabel A) l tr
    | .Sender1 S k => keyOf (u1 S) (expLabel k) k tr
    | .Sender0a S k => S.Publishable tr ∧ keyOf (u1 S) (expLabel k) k tr
    | .Receiver0b _ _ _ => True
    | .Receiver0b_check rid S c v => v = true() → honestW (u1 S) c tr ∨ badSetup rid S tr.erase
    | .Receiver1 rid S c => honestW (u1 S) c tr ∨ badSetup rid S tr.erase
    | .Sender S kOld k => (kOld.Invariant tr ∧ kOld.label tr = expLabel kOld) ∧ keyOf (uN S) (expLabel k) k tr
    | .Receiver rid S data mac ck ckNew => badSetup rid S tr.erase ∨ badExp rid tr.erase ∨
        macOk rid S data mac ck ckNew tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, hp, h⟩ := h; exact ⟨l, hp, lift3 hle h⟩
    | Sender1 S k => exact lift3 hle h
    | Sender0a S k => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, lift3 hle h.2⟩
    | Receiver0b => trivial
    | Receiver0b_check rid S c v =>
      exact fun hv => (h hv).imp (honestW_later hle) (badSetup_later he)
    | Receiver1 rid S c => exact h.imp (honestW_later hle) (badSetup_later he)
    | Sender S kOld k =>
      refine ⟨⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1.1, ?_⟩, lift3 hle h.2⟩
      rw [← Bytes.label.mono kOld tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1.1)]
      exact h.1.2
    | Receiver rid S data mac ck ckNew =>
      rcases h with h | h | h
      · exact .inl (badSetup_later he h)
      · exact .inr (.inl (badExp_later he h))
      · refine .inr (.inr fun k0 h1 h2 => ?_)
        rcases h k0 h1 h2 with ⟨hs, hc⟩ | hb
        · exact .inl ⟨sentAt_later he hs, honestW_later hle hc⟩
        · exact .inr (badExp_later he hb)

/-- A claim `FromSender(rid, S, m)`: `S` sent `m`, or one of the two failures. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .FromSender rid S m => sentAt S m tr.erase ∨ badSetup rid S tr.erase ∨ badExp rid tr.erase
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Helpers -/

theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem ef (xs : List Bytes) : app sig "f" xs = node "f" xs := app_free sig_known rfl (by decide)
theorem eMAC (xs : List Bytes) : app sig "MAC" xs = node "MAC" xs := app_free sig_known rfl (by decide)
theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem etrue : true() = node "true" [] := app_free sig_known rfl (by decide)

theorem f_inj {a b : Bytes} (h : f(a) = f(b)) : a = b := by
  rw [ef, ef] at h; simpa using (node_inj h).2

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [epk, epk] at h; simpa using (node_inj h).2

/-- A commitment `f(k)` is publishable: `f` has a public label. -/
theorem f_pub {k : Bytes} {tr : ProofTrace} (h : k.Invariant tr) : f(k).Publishable tr := by
  rw [ef]
  refine ⟨(node_Invariant_kdf (by decide) (by decide) [k] tr).2 (by simpa using h), ?_⟩
  rw [node_label_kdf (by decide) (by decide)]
  intro _ _ _
  rw [Label.isCorrupt_join]
  exact .inl trivial

/-- A MAC `MAC(m, k)` is publishable if its message is invariant and the MAC predicate holds or the
    key is publishable. -/
theorem macR_publishable {tr : ProofTrace} {m k : Bytes} (hm : m.Invariant tr) (hk : k.Invariant tr)
    (hp : AppPreds.macPred k m tr ∨ k.Publishable tr) : MAC(m, k).Publishable tr := by
  rw [eMAC]
  have hd : ¬ ("MAC" ∈ destructors ∨ "MAC" = "pk") := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm], by rw [shape_role (ρ := .macR) (by decide) (by decide)]; exact hp⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg hd, shape_role (ρ := .macR) (by decide) (by decide)]
  exact Label.canFlow_refl _ _

/-- A received MAC: the MAC predicate of its key, or a publishable key. -/
theorem macR_inv {tr : ProofTrace} {m k : Bytes} (h : MAC(m, k).Publishable tr) :
    AppPreds.macPred k m tr ∨ k.Publishable tr := by
  rw [eMAC] at h
  have hi := h.1
  rw [node_Invariant, shape_role (ρ := .macR) (by decide) (by decide)] at hi
  exact hi.2

/-- `verify(s, m, p) = true`: `s = sign(m, k)` and `p = pk(k)`. -/
theorem verify_true {s m p : Bytes} (h : verify(s, m, p) = true()) :
    ∃ k, s = sign(m, k) ∧ p = pk(k) := by
  rw [etrue] at h
  rcases app_verify sig_known rfl s m p with ⟨k, hs, hp, -⟩ | hv
  · exact ⟨k, by rw [esign]; exact hs, by rw [epk]; exact hp⟩
  · rw [hv] at h
    exact absurd (node_inj h).1 (by decide)

/-- A corrupt sender key: its commitment expired. -/
theorem exp_of_corrupt {k : Bytes} {tr : ProofTrace} (hl : k.label tr = expLabel k)
    (h : (k.label tr).CanFlow Label.pub tr.erase) :
    ∃ e, ActionAt tr.erase e (LAction.user (Action.CommitExpired f(k))) := by
  have hc := corrupt_of_canFlow h
  rw [hl] at hc
  exact hc

/-- An action in the trace before a step is logged before the step's position. -/
theorem lt_length {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) : j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rwa [Trace.length_erase] at this

/-- A sender key after its commitment expired is publishable. -/
theorem key_pub {k : Bytes} {tr : ProofTrace} {e : Nat} (hi : k.Invariant tr) (hl : k.label tr = expLabel k)
    (he : ActionAt tr.erase e (LAction.user (Action.CommitExpired f(k)))) : k.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun trL hL _ => ⟨e, actionAt_later hL he⟩⟩

theorem fresh_pub {n : Nat} {fr : Vector Bytes n} {tr tr' : ProofTrace} (hle : tr ≤ tr') {i : Nat} (hi : i < n)
    (h : fr[i].Invariant tr ∧ fr[i].label tr = Label.pub ∧ fr[i].HasUsage Usage.nothing tr) : fr[i].Publishable tr' := by
  have h' := lift3 hle h
  exact ⟨h'.1, by rw [h'.2.1]; exact Label.canFlow_refl _ _⟩

/-! ## The rules keep the invariant -/

theorem keypair_ok : RuleInv Generate_Keypair (fun σ _ => (fun _ => revLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Generate_Keypair, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Generate_Keypair, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨_, rfl, h0⟩
  · intro o ho
    simp only [Generate_Keypair, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInvF Reveal_Ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltk))) (by simp [Reveal_Ltk])
  simp only [Prem.fact, stateInv_user] at h
  have h : keyOf (ltkUsage σ.A) (revLabel σ.A) σ.ltk tr := h
  refine ⟨by simp [eventInv_mkInstance, Reveal_Ltk, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Reveal_Ltk], ?_⟩⟩
  have h' := lift3 hle h
  intro o ho
  simp only [Reveal_Ltk, List.mem_singleton] at ho
  subst ho
  refine ⟨h'.1, ?_⟩
  rw [h'.2.1]
  exact fun trL hL _ => ⟨tr.length, actionAt_later hL (actionAt_of_loggedAt hlog (by simp [Reveal_Ltk]))⟩⟩

theorem setup_ok : RuleInv Sender_Setup (fun σ _ => (fun x => expLabel x, u1 σ.S)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Sender_Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Sender_Setup]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [Sender_Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact ⟨isPub_publishable hwf tr', h0⟩⟩

theorem sender0a_ok : RuleInv Sender0a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Sender0a σ.S σ.k1))) (by simp [Sender0a])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.R, σ.S, σ.nR⟫)) (by simp [Sender0a])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.ltkS))) (by simp [Sender0a])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  have h3 : keyOf (ltkUsage σ.S) (revLabel σ.S) σ.ltkS tr := h3
  obtain ⟨hS, hk⟩ := h1
  refine ⟨by simp [eventInv_mkInstance, Sender0a, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Sender0a], ?_⟩⟩
  have P := fun x hx => Bytes.Publishable.mono_fast x tr tr' hle hx
  have hk' := lift3 hle hk
  have hl' := lift3 hle h3
  have hR := P _ (tuple_args_publishable sig_known rfl h2 (by simp) σ.R (by simp))
  have hnR := P _ (tuple_args_publishable sig_known rfl h2 (by simp) σ.nR (by simp))
  have hf := f_pub hk'.1
  have hm : ⟪f(σ.k1), σ.nR⟫.Publishable tr' := tuple_pub (by simp) (by simp [hf, hnR])
  intro o ho
  simp only [Sender0a, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨P _ hS, hR, hf, ?_⟩
  rw [esign]
  refine sign_publishable hm.1 hl'.1 ?_
  rcases hl'.2.2 with hu | hu
  · refine .inl ?_
    rw [hu]
    intro A hA c n he
    obtain rfl := ltkUsage_inj hA
    have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, -⟩ := this
    exact ⟨σ.k1, rfl, Bytes.wellFormed_of_invariant _ _ hk'.1, hk'.2.1, hk'.2.2⟩
  · exact .inr ⟨hl'.1, hu⟩⟩

theorem receiver0a_ok : RuleInv Receiver0a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Receiver0a, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [Receiver0a, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [Receiver0a, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hwf.1 tr', isPub_publishable hwf.2 tr', fresh_pub hle (by decide) (hfr 0 (by decide))⟩⟩

theorem receiver0b_ok : RuleInvF Receiver0b (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))) (by simp [Receiver0b])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.S, σ.R, σ.commit_k1, σ.signature⟫)) (by simp [Receiver0b])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h2 h3
  obtain ⟨l, hpk, hl⟩ := h2
  have hsg := tuple_args_publishable sig_known rfl h3 (by simp) σ.signature (by simp)
  refine ⟨by simp [eventInv_mkInstance, Receiver0b, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [Receiver0b]⟩⟩
  have he := Trace.erase.mono tr tr' hle
  have hset : ActionAt tr'.erase tr.length (LAction.user (Action.Setup fr[0])) :=
    actionAt_of_loggedAt hlog (by simp [Receiver0b] <;> rfl)
  intro c hc
  simp only [Receiver0b, List.mem_singleton] at hc
  subst hc
  intro hv
  obtain ⟨k, hs, hp⟩ := verify_true hv
  rw [hpk] at hp
  obtain rfl := pk_inj hp
  rw [hs, esign] at hsg
  have hbad : (l.label tr).CanFlow Label.pub tr.erase → badSetup fr[0] σ.S tr'.erase := by
    intro hc
    have hc' := corrupt_of_canFlow hc
    rw [hl.2.1] at hc'
    obtain ⟨j, hj⟩ := hc'
    exact ⟨tr.length, j, hset, actionAt_later he hj, lt_length hj⟩
  rcases sign_inv hsg with hp | hkp
  · rcases hl.2.2 with hu | hu
    · rw [hu] at hp
      exact .inl (honestW_later hle (hp σ.S rfl σ.commit_k1 σ.nR rfl))
    · exact .inr (hbad hu)
  · exact .inr (hbad hkp.2)⟩

theorem check_ok : RuleInv Receiver0b_check (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Receiver0b_check σ.nR σ.S σ.commit_k1 true())))
    (by simp [Receiver0b_check])
  simp only [Prem.fact, stateInv_user] at h
  have h := h rfl
  refine ⟨by simp [eventInv_mkInstance, Receiver0b_check, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Receiver0b_check]⟩⟩
  intro c hc
  simp only [Receiver0b_check, List.mem_singleton] at hc
  subst hc
  exact h.imp (honestW_later hle) (badSetup_later (Trace.erase.mono tr tr' hle))⟩

/-- The labels of a step that generates a message and a next key. -/
def stepL (S : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  (fun x => if i = 1 then expLabel x else Label.pub, if i = 1 then uN S else Usage.nothing)

theorem send1_ok : RuleInvF Send1 (fun σ i => stepL σ.S i) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Sender1 σ.S σ.k1))) (by simp [Send1])
  simp only [Prem.fact, stateInv_user] at h
  have h : keyOf (u1 σ.S) (expLabel σ.k1) σ.k1 tr := h
  refine ⟨by simp [eventInv_mkInstance, Send1, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have hk := lift3 hle h
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = Label.pub ∧ fr[0].HasUsage Usage.nothing tr := hfr 0 (by decide)
  have h1 : fr[1].Invariant tr ∧ fr[1].label tr = expLabel fr[1] ∧ fr[1].HasUsage (uN σ.S) tr := hfr 1 (by decide)
  have h1' := lift3 hle h1
  have hm := fresh_pub hle (by decide) h0
  have hd : ⟪fr[0], f(fr[1])⟫.Publishable tr' := tuple_pub (by simp) (by simp [hm, f_pub h1'.1])
  have hsent : sentAt σ.S ⟪fr[0], f(fr[1])⟫ tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [Send1] <;> rfl)⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Send1, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨hk.1, hk.2.1⟩, h1'⟩
  · intro o ho
    simp only [Send1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hd, macR_publishable hd.1 hk.1 ?_⟩
    rcases hk.2.2 with hu | hu
    · refine .inl fun S' => ⟨fun h1u => ?_, fun h1u => (u1_ne_uN (hu.symm.trans h1u)).elim⟩
      obtain rfl := u1_inj (hu.symm.trans h1u)
      exact ⟨fr[0], _, rfl, hsent, fr[1], rfl, Bytes.wellFormed_of_invariant _ _ h1'.1, h1'.2.1, h1'.2.2⟩
    · exact .inr ⟨hk.1, hu⟩⟩

theorem sendN_ok : RuleInvF SendN (fun σ i => stepL σ.S i) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Sender σ.S σ.kOld σ.k))) (by simp [SendN])
  simp only [Prem.fact, stateInv_user] at h
  have h : (σ.kOld.Invariant tr ∧ σ.kOld.label tr = expLabel σ.kOld) ∧ keyOf (uN σ.S) (expLabel σ.k) σ.k tr := h
  obtain ⟨⟨hoi, hol⟩, hk⟩ := h
  refine ⟨by simp [eventInv_mkInstance, SendN, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have hk := lift3 hle hk
  have hoi' := Bytes.Invariant.mono_fast _ tr tr' hle hoi
  have hol' : σ.kOld.label tr' = expLabel σ.kOld := by
    rw [← Bytes.label.mono σ.kOld tr tr' hle (Bytes.wellFormed_of_invariant _ _ hoi)]; exact hol
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = Label.pub ∧ fr[0].HasUsage Usage.nothing tr := hfr 0 (by decide)
  have h1 : fr[1].Invariant tr ∧ fr[1].label tr = expLabel fr[1] ∧ fr[1].HasUsage (uN σ.S) tr := hfr 1 (by decide)
  have h1' := lift3 hle h1
  have hm := fresh_pub hle (by decide) h0
  have hold : σ.kOld.Publishable tr' :=
    key_pub hoi' hol' (actionAt_of_loggedAt hlog (by simp [SendN]))
  have hd : ⟪fr[0], f(fr[1]), σ.kOld⟫.Publishable tr' :=
    tuple_pub (by simp) (by simp [hm, f_pub h1'.1, hold])
  have hsent : sentAt σ.S ⟪fr[0], f(fr[1]), σ.kOld⟫ tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [SendN] <;> rfl)⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [SendN, List.mem_singleton] at hc
    subst hc
    exact ⟨⟨hk.1, hk.2.1⟩, h1'⟩
  · intro o ho
    simp only [SendN, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hd, macR_publishable hd.1 hk.1 ?_⟩
    rcases hk.2.2 with hu | hu
    · refine .inl fun S' => ⟨fun h1u => (u1_ne_uN (h1u.symm.trans hu)).elim, fun hNu => ?_⟩
      obtain rfl := uN_inj (hu.symm.trans hNu)
      exact ⟨fr[0], _, σ.kOld, rfl, hsent, fr[1], rfl, Bytes.wellFormed_of_invariant _ _ h1'.1, h1'.2.1, h1'.2.2⟩
    · exact .inr ⟨hk.1, hu⟩⟩

/-- A received MAC under an honest commitment (with the usage `u`): honest, or its key's
    commitment had expired before the step that assumes it unexpired. -/
theorem recv_mac {u : Usage} {rid ck data mac : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr')
    (hck : honestW u ck tr) (hmac : mac.Publishable tr)
    (hassume : ActionAt tr'.erase tr.length (LAction.user (Action.AssumeCommitNotExpired rid ck))) :
    ∀ k0, mac = MAC(data, k0) → ck = f(k0) →
      (∃ k, ck = f(k) ∧ AppPreds.macPred k data tr ∧ k.usage tr = u) ∨ badExp rid tr'.erase := by
  intro k0 h1 h2
  obtain ⟨k, hc, hwf, hl, hu⟩ := hck
  obtain rfl := f_inj (h2.symm.trans hc)
  rw [h1] at hmac
  have hbad : (k0.label tr).CanFlow Label.pub tr.erase → badExp rid tr'.erase := by
    intro hcf
    obtain ⟨e, he⟩ := exp_of_corrupt hl hcf
    exact ⟨_, tr.length, e, hassume, by rw [h2]; exact actionAt_later (Trace.erase.mono tr tr' hle) he, lt_length he⟩
  rcases macR_inv hmac with hp | hkp
  · rcases hu with hu | hu
    · exact .inl ⟨k0, h2, hp, hu⟩
    · exact .inr (hbad hu)
  · exact .inr (hbad hkp.2)

theorem recv1_ok : RuleInvF Recv1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Receiver1 σ.rid σ.S σ.commit_k1))) (by simp [Recv1])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪σ.m1, σ.commit_k2⟫, σ.mac1⟫)) (by simp [Recv1])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have hmac := tuple_args_publishable sig_known rfl h2 (by simp) σ.mac1 (by simp)
  refine ⟨by simp [eventInv_mkInstance, Recv1, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [Recv1]⟩⟩
  have he := Trace.erase.mono tr tr' hle
  have hassume : ActionAt tr'.erase tr.length (LAction.user (Action.AssumeCommitNotExpired σ.rid σ.commit_k1)) :=
    actionAt_of_loggedAt hlog (by simp [Recv1])
  intro c hc
  simp only [Recv1, List.mem_singleton] at hc
  subst hc
  rcases h1 with hck | hb
  · refine .inr (.inr fun k0 hm hk0 => ?_)
    rcases recv_mac hle hck hmac hassume k0 hm hk0 with ⟨k, -, hp, hu⟩ | hb
    · obtain ⟨x, c, hd, hs, hc⟩ := (hp σ.S).1 hu
      have := tuple_inj sig_known rfl (by simp) hd
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl⟩ := this
      exact .inl ⟨sentAt_later he hs, honestW_later hle hc⟩
    · exact .inr hb
  · exact .inl (badSetup_later he hb)⟩

theorem recvN_ok : RuleInvF RecvN (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪⟪σ.m, σ.commit_kNew, σ.kOld⟫, σ.mac⟫)) (by simp [RecvN])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Receiver σ.rid σ.S σ.dataOld MAC(σ.dataOld, σ.kOld)
    f(σ.kOld) σ.commit_k))) (by simp [RecvN])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2
  have hmac := tuple_args_publishable sig_known rfl h1 (by simp) σ.mac (by simp)
  -- the old state: its MAC verifies under its commitment
  have hold : (sentAt σ.S σ.dataOld tr.erase ∧ honestW (uN σ.S) σ.commit_k tr) ∨ badSetup σ.rid σ.S tr.erase ∨
      badExp σ.rid tr.erase := by
    rcases h2 with hb | hb | hok
    · exact .inr (.inl hb)
    · exact .inr (.inr hb)
    · rcases hok σ.kOld rfl rfl with h | hb
      · exact .inl h
      · exact .inr (.inr hb)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [RecvN]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [RecvN, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases hold with ⟨hs, -⟩ | hb | hb
      · exact .inl hs
      · exact .inr (.inl hb)
      · exact .inr (.inr hb)
    · trivial
  have he := Trace.erase.mono tr tr' hle
  have hassume : ActionAt tr'.erase tr.length (LAction.user (Action.AssumeCommitNotExpired σ.rid σ.commit_k)) :=
    actionAt_of_loggedAt hlog (by simp [RecvN])
  intro c hc
  simp only [RecvN, List.mem_singleton] at hc
  subst hc
  rcases hold with ⟨-, hck⟩ | hb | hb
  · refine .inr (.inr fun k0 hm hk0 => ?_)
    rcases recv_mac hle hck hmac hassume k0 hm hk0 with ⟨k, -, hp, hu⟩ | hb
    · obtain ⟨x, c, y, hd, hs, hc⟩ := (hp σ.S).2 hu
      have := tuple_inj sig_known rfl (by simp) hd
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, -⟩ := this
      exact .inl ⟨sentAt_later he hs, honestW_later hle hc⟩
    · exact .inr hb
  · exact .inl (badSetup_later he hb)
  · exact .inr (.inl (badExp_later he hb))⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, keypair_ok.toF⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, setup_ok.toF⟩
  · exact ⟨_, sender0a_ok.toF⟩
  · exact ⟨_, receiver0a_ok.toF⟩
  · exact ⟨_, receiver0b_ok⟩
  · exact ⟨_, check_ok.toF⟩
  · exact ⟨_, send1_ok⟩
  · exact ⟨_, recv1_ok⟩
  · exact ⟨_, sendN_ok⟩
  · exact ⟨_, recvN_ok⟩

/-! ## The lemma -/

/-- **`authentic`**, proven with Bob DyLean's methodology: a receiver's claim comes from a state whose
    MAC verified under an honest commitment, so the sender sent the data; or the sender's long-term
    key was revealed before the receiver's set-up; or a key was released before the receiver
    assumed its commitment unexpired. -/
theorem authentic_proof : authentic := by
  intro tr h _ _ rid S m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨_, _, _, hev⟩ := act_inv hinv hi
  change sentAt S m (trP.prefix i).erase ∨ badSetup rid S (trP.prefix i).erase ∨ badExp rid (trP.prefix i).erase at hev
  simp only [Trace.erase_prefix] at hev
  rcases hev with ⟨j, hj⟩ | ⟨s, j, hs, hj, hlt⟩ | ⟨c, ne, e, hne, he, hlt⟩
  · obtain ⟨hji, hj⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj, hji⟩
  · exact .inr (.inl ⟨s, j, (actionAt_prefix hs).2, (actionAt_prefix hj).2, hlt⟩)
  · obtain ⟨hnei, hne⟩ := actionAt_prefix hne
    exact .inr (.inr ⟨c, ne, e, hne, (actionAt_prefix he).2, hlt, hnei⟩)

end TESLA_Scheme1
