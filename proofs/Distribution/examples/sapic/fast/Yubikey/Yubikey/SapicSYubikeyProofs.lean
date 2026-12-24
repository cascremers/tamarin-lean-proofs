/-
  Design document §14 item 31, §16 (D70, D152): `init_server`, `one_count_foreach_login` and
  `injective_correspondance` of `examples/sapic/fast/Yubikey/Yubikey.spthy`, on Tamarin's
  translation of the processes, proven with Bob DyLean's methodology, without hypotheses (the
  theory copy and `no_replay` are those of `Distribution/examples/sapic/fast/Yubikey/Yubikey/SapicRYubikeyProofs.lean`).

  The proof runs in the restricted transition system (`TamarinDyLean/ProtocolProofs/Restricted.lean`), whose steps
  keep `P`: the restrictions `set_in` and `predicate_eq`, and `SemiUniq` (one instance of the
  top-level process per store key `SL_pid`, from the origin lemmas). So the server's
  `lookup SL_pid as tuple` returns the last tuple `<secretid, k, c>` inserted under `SL_pid`, whose
  key `k` is the Yubikey's key of that instance; and the Yubikey's lookups of `YL_pid` return a
  counter that it inserted.

  Labels and usages: the store keys `SL_pid` and `YL_pid` are secret, with the usages `slU` and
  `ylU` (so a store key of one kind is not one of the other); a Yubikey's key `k` is secret, with
  the usage `keyUsage SL_pid`; all other fresh values are public. The encryption predicate of a key
  of `SL_pid` (`encPredK`, which sees the key): an encrypted `<sid, tc, npr>` was made after
  `YubiPress(L_pid, sid, k, tc)` and `YubiInit(L_pid, sid, k)`, where `L_pid` is the identity of
  the instance of `SL_pid` (`Link`). The server receives `senc(<secretid, tc, npr>, k)`, finds `k`
  in the store under its `SL_pid`, and so learns that the Yubikey of its instance pressed its
  button with the counter `tc`, after its initialisation: `InitStuff` and `Login` record this.
-/
import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicRYubikey
import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicRYubikeyProofs
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace Yubikey

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- The usages of the store keys of the server (`SL_pid`) and of the Yubikey (`YL_pid`). -/
def slU : Usage := { type := "YubikeySL", tag := "", data := none }
def ylU : Usage := { type := "YubikeyYL", tag := "", data := none }

/-- The usage of the key of the instance with the server's store key `sl`. -/
def keyUsage (sl : Bytes) : Usage := { type := "YubikeyKey", tag := "", data := some sl }

theorem keyUsage_inj {a b : Bytes} (h : keyUsage a = keyUsage b) : a = b := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The instance of the top-level process with the identity `L` and the store key `SL`. -/
def Link (L SL : Bytes) (te : ExecTrace) : Prop := ∃ a b c, Stored te (Fact.Semistate_11111111 a L SL b c)

theorem Link.later {L SL : Bytes} {t1 t2 : ExecTrace} (hle : t1 ≤ t2) (h : Link L SL t1) : Link L SL t2 :=
  let ⟨a, b, c, hs⟩ := h; ⟨a, b, c, hs.later hle⟩

/-- An honest encryption under the key of `SL_pid`: `<sid, tc, npr>`, after the Yubikey of that
    instance pressed its button with the counter `tc`, after its initialisation. -/
instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK k u m tr := ∀ sl, u = keyUsage sl → ∃ L sid tc npr, m = ⟪sid, tc, npr⟫ ∧ Link L sl tr.erase ∧
    (∃ i, ActionAt tr.erase i (LAction.user (Action.YubiPress L sid k tc))) ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.YubiInit L sid k)))
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  encPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h sl hu
    have he := Trace.erase.mono _ _ hle
    obtain ⟨L, sid, tc, npr, hm, hl, ⟨i, hi⟩, ⟨j, hj⟩⟩ := h sl hu
    exact ⟨L, sid, tc, npr, hm, hl.later he, ⟨i, actionAt_later he hi⟩, ⟨j, actionAt_later he hj⟩⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def slOk (sl : Bytes) (tr : ProofTrace) : Prop := sl.Invariant tr ∧ sl.label tr = Label.secret ∧ sl.HasUsage slU tr
def ylOk (yl : Bytes) (tr : ProofTrace) : Prop := yl.Invariant tr ∧ yl.label tr = Label.secret ∧ yl.HasUsage ylU tr
/-- The key `k` of the instance of `sl`. -/
def kOk (sl k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage (keyUsage sl) tr

/-- The values of an instance: its store keys and its public identity. -/
def base (L SL YL : Bytes) (tr : ProofTrace) : Prop := slOk SL tr ∧ ylOk YL tr ∧ L.Publishable tr
def baseL (L SL YL : Bytes) (tr : ProofTrace) : Prop := base L SL YL tr ∧ Link L SL tr.erase
def kst (L SL YL k : Bytes) (tr : ProofTrace) : Prop := baseL L SL YL tr ∧ kOk SL k tr
def sst (L SL YL k sid : Bytes) (tr : ProofTrace) : Prop := kst L SL YL k tr ∧ sid.Publishable tr
/-- The Yubikey of an instance, after its initialisation. -/
def yk (L SL YL k sid : Bytes) (tr : ProofTrace) : Prop :=
  sst L SL YL k sid tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiInit L sid k))

/-- The server after it received `senc(<sid, tc, npr>, k)`. -/
def srv0 (L SL k sid tc npr : Bytes) (tr : ProofTrace) : Prop :=
  slOk SL tr ∧ Link L SL tr.erase ∧ (senc(⟪sid, tc, npr⟫, k)).Publishable tr

/-- A value stored under `SL`: a tuple with `SL`'s key. -/
def tupOk (sl v : Bytes) (tr : ProofTrace) : Prop := ∃ sid k c, v = ⟪sid, k, c⟫ ∧ kOk sl k tr

/-- The server after `if tuple = <sid, k, otc>`. -/
def srvOk (L SL k sid tuple otc tc : Bytes) (tr : ProofTrace) : Prop :=
  slOk SL tr ∧ kOk SL k tr ∧ tuple = ⟪sid, k, otc⟫ ∧
    (∃ i, ActionAt tr.erase i (LAction.user (Action.YubiPress L sid k tc))) ∧
    (∃ j, ActionAt tr.erase j (LAction.user (Action.YubiInit L sid k)))

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) : x.Invariant tr2 :=
  Bytes.Invariant.mono_fast _ _ _ hle h

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem act_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {a : Action}
    (h : ∃ j, ActionAt tr1.erase j (LAction.user a)) : ∃ j, ActionAt tr2.erase j (LAction.user a) :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩

theorem base_later {L SL YL : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : base L SL YL tr1) :
    base L SL YL tr2 :=
  ⟨lift3 hle h.1, lift3 hle h.2.1, pub_later hle h.2.2⟩

theorem baseL_later {L SL YL : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : baseL L SL YL tr1) :
    baseL L SL YL tr2 :=
  ⟨base_later hle h.1, h.2.later (Trace.erase.mono _ _ hle)⟩

theorem kst_later {L SL YL k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : kst L SL YL k tr1) :
    kst L SL YL k tr2 :=
  ⟨baseL_later hle h.1, lift3 hle h.2⟩

theorem sst_later {L SL YL k sid : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : sst L SL YL k sid tr1) :
    sst L SL YL k sid tr2 :=
  ⟨kst_later hle h.1, pub_later hle h.2⟩

theorem yk_later {L SL YL k sid : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : yk L SL YL k sid tr1) :
    yk L SL YL k sid tr2 :=
  ⟨sst_later hle h.1, act_later hle h.2⟩

theorem srv0_later {L SL k sid tc npr : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : srv0 L SL k sid tc npr tr1) : srv0 L SL k sid tc npr tr2 :=
  ⟨lift3 hle h.1, h.2.1.later (Trace.erase.mono _ _ hle), pub_later hle h.2.2⟩

theorem tupOk_later {sl v : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : tupOk sl v tr1) : tupOk sl v tr2 :=
  let ⟨sid, k, c, he, hk⟩ := h; ⟨sid, k, c, he, lift3 hle hk⟩

theorem srvOk_later {L SL k sid tuple otc tc : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : srvOk L SL k sid tuple otc tc tr1) : srvOk L SL k sid tuple otc tc tr2 :=
  ⟨lift3 hle h.1, lift3 hle h.2.1, h.2.2.1, act_later hle h.2.2.2.1, act_later hle h.2.2.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 SL | .State_111 _ SL => slOk SL tr
    | .State_1111 _ SL YL | .State_11111 _ SL _ YL => slOk SL tr ∧ ylOk YL tr
    | .State_111111 _ L SL _ YL | .State_1111111 _ L SL _ YL | .Semistate_11111111 _ L SL _ YL => base L SL YL tr
    | .State_11111111 _ L SL _ YL | .State_111111111 _ L SL _ YL | .State_111111112 _ L SL _ YL
    | .State_1111111111 _ L SL _ YL => baseL L SL YL tr
    | .State_11111111111 _ L SL _ _ k _ npr sid tc | .State_111111111111 _ _ L SL _ _ k _ npr sid tc =>
        srv0 L SL k sid tc npr tr
    | .State_1111111111111 _ _ L SL _ _ k _ npr sid tc tuple
    | .State_11111111111111 _ _ L SL _ _ k _ npr _ sid tc tuple => srv0 L SL k sid tc npr tr ∧ tupOk SL tuple tr
    | .State_111111111111111 _ _ L SL _ _ k _ _ otc sid tc tuple
    | .State_1111111111111111 _ _ L SL _ _ k _ _ otc sid tc tuple
    | .State_11111111111111111 _ _ L SL _ _ k _ _ otc sid tc tuple
    | .State_111111111111111111 _ _ L SL _ _ k _ _ otc sid tc tuple => srvOk L SL k sid tuple otc tc tr
    | .State_1111111121 _ L SL _ YL k | .State_11111111211 _ L SL _ YL k => kst L SL YL k tr
    | .State_111111112111 _ L SL _ YL k sid | .State_1111111121111 _ L SL _ YL k sid
    | .State_11111111211111 _ L SL _ YL k sid => sst L SL YL k sid tr
    | .State_111111112111111 _ L SL _ YL k sid | .Semistate_1111111121111111 _ L SL _ YL k sid
    | .State_1111111121111111 _ L SL _ YL k sid | .State_11111111211111111 _ L SL _ YL k sid
    | .Semistate_111111112111111111 _ L SL _ YL k sid | .State_111111112111111111 _ L SL _ YL k sid
    | .State_1111111121111111111 _ L SL _ YL k sid | .State_1111111121111111112 _ L SL _ YL k sid
    | .State_11111111211111111111 _ L SL _ YL _ k sid | .State_11111111211111111121 _ L SL _ YL k _ sid =>
        yk L SL YL k sid tr
    | .State_111111112111111111111 _ L SL _ YL _ sc k sid | .State_1111111121111111111111 _ L SL _ YL _ sc k sid =>
        yk L SL YL k sid tr ∧ sc.Publishable tr
    | .State_111111112111111111211 _ L SL _ YL k _ sid tc | .State_1111111121111111112111 _ L SL _ YL k _ _ sid tc =>
        yk L SL YL k sid tr ∧ tc.Publishable tr
    | .State_11111111211111111121111 _ L SL _ YL k _ nonce _ sid tc =>
        yk L SL YL k sid tr ∧ tc.Publishable tr ∧ nonce.Publishable tr
    | .State_111111112111111111211111 _ L SL _ YL k _ nonce npr _ sid tc =>
        yk L SL YL k sid tr ∧ tc.Publishable tr ∧ nonce.Publishable tr ∧ npr.Publishable tr
    | .State_1111111121111111112111111 _ L SL _ YL k _ nonce npr _ sid tc =>
        (yk L SL YL k sid tr ∧ tc.Publishable tr ∧ nonce.Publishable tr ∧ npr.Publishable tr) ∧
          ∃ i, ActionAt tr.erase i (LAction.user (Action.YubiPress L sid k tc))
    | .State_11111111211111111121111111 _ _ _ _ YL _ _ _ _ _ _ tc => ylOk YL tr ∧ tc.Publishable tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h
      | exact ⟨lift3 hle h.1, lift3 hle h.2⟩
      | exact base_later hle h
      | exact baseL_later hle h
      | exact srv0_later hle h
      | exact ⟨srv0_later hle h.1, tupOk_later hle h.2⟩
      | exact srvOk_later hle h
      | exact kst_later hle h
      | exact sst_later hle h
      | exact yk_later hle h
      | exact ⟨yk_later hle h.1, pub_later hle h.2⟩
      | exact ⟨yk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2⟩
      | exact ⟨yk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
      | exact ⟨⟨yk_later hle h.1.1, pub_later hle h.1.2.1, pub_later hle h.1.2.2.1, pub_later hle h.1.2.2.2⟩,
          act_later hle h.2⟩
      | exact ⟨lift3 hle h.1, pub_later hle h.2⟩

/-- What an `Insert(x, v)` says: under a server's store key, a tuple with the key of its instance;
    under a Yubikey's store key, a publishable counter. -/
def insOk (x v : Bytes) (tr : ProofTrace) : Prop := (slOk x tr ∧ tupOk x v tr) ∨ (ylOk x tr ∧ v.Publishable tr)

/-- `InitStuff(pid, sid, k, tuple, otc, tc)` and `Login(pid, k, tc)`: what the lemmas say, on the
    prefix where they are logged. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Insert x v => insOk x v tr
    | .InitStuff pid sid k tuple otc _ =>
        tuple = ⟪sid, k, otc⟫ ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.YubiInit pid sid k))
    | .Login pid k tc => ∃ j sid, ActionAt tr.erase j (LAction.user (Action.YubiPress pid sid k tc))
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

#sapic_origin_kit

/-! ## Messages and usages -/

theorem hsenc (m k : Bytes) : senc(m, k) = node "senc" [m, k] := app_free sig_known rfl (by decide)

theorem tuple3_inj {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_pub {a b c : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) : (⟪a, b, c⟫).Publishable tr :=
  tuple_publishable sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha, hb, hc⟩)

theorem union_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (app sig "union" [a, b]).Publishable tr :=
  app_publishable sig_known _ _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha, hb⟩)

/-- A secret value has the usage it was given. -/
theorem usage_of {x : Bytes} {u : Usage} {tr : ProofTrace} (hl : x.label tr = Label.secret) (hu : x.HasUsage u tr) :
    x.usage tr = u := by
  rcases hu with hu | hu
  · exact hu
  · rw [hl] at hu; exact (secret_not_pub hu).elim

theorem slU_ne_ylU : slU ≠ ylU := by simp [slU, ylU]

/-- A store key of the server is not one of a Yubikey. -/
theorem sl_not_yl {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hy : ylOk x tr1) (hs : slOk x tr2) : False := by
  have h1 := usage_of hy.2.1 hy.2.2
  have h2 := usage_of hs.2.1 hs.2.2
  rw [← Bytes.usage.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hy.1), h1] at h2
  exact slU_ne_ylU h2.symm

/-- A store key of a Yubikey is not one of the server. -/
theorem yl_not_sl {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hs : slOk x tr1) (hy : ylOk x tr2) : False := by
  have h1 := usage_of hs.2.1 hs.2.2
  have h2 := usage_of hy.2.1 hy.2.2
  rw [← Bytes.usage.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ hs.1), h1] at h2
  exact slU_ne_ylU h2

/-! ## The restricted transition system -/

/-- One instance of the top-level process per store key `SL_pid`. -/
def SemiUniq (te : ExecTrace) : Prop :=
  ∀ a0 a1 a2 a3 a4 b0 b1 b3 b4, Stored te (Fact.Semistate_11111111 a0 a1 a2 a3 a4) →
    Stored te (Fact.Semistate_11111111 b0 b1 a2 b3 b4) → a1 = b1

/-- **The properties that the steps keep**: `set_in`, `predicate_eq` and `SemiUniq`. -/
def P (tr : ExecTrace) : Prop := set_in tr ∧ predicate_eq tr ∧ SemiUniq tr

theorem P_closed : PrefixClosed P := fun tr1 tr2 hle ⟨h1, h2, h3⟩ =>
  ⟨SetIn.prefixClosed Action.Insert Action.IsIn tr1 tr2 hle h1,
   fun i a b hi => h2 i a b (actionAt_later hle hi),
   fun a0 a1 a2 a3 a4 b0 b1 b3 b4 hs hs' => h3 a0 a1 a2 a3 a4 b0 b1 b3 b4 (hs.later hle) (hs'.later hle)⟩

/-- `SemiUniq` with the origin lemmas: one step of `p_0_1111111` stores `Semistate_11111111` for an
    `SL_pid` (`same_Semistate_11111111_2`, D82). -/
theorem semiUniq {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr) : SemiUniq tr := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  intro a0 a1 a2 a3 a4 b0 b1 b3 b4 ⟨u, hu⟩ ⟨u', hu'⟩
  have hu1 := es_of_build_at trace_disjoint hu
  have hu2 := es_of_build_at trace_disjoint hu'
  have := same_Semistate_11111111_2 hes hl hu1 hu2
  subst this
  rw [hu1] at hu2
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.Semistate_11111111.injEq] at hu2
  exact hu2.2.1

/-- The invariant of an `Insert` logged at `i`. -/
theorem ins_inv {trP : ProofTrace} (hinv : trP.Invariant) {i : Nat} {x v : Bytes}
    (h : ActionAt trP.erase i (LAction.user (Action.Insert x v))) : insOk x v (trP.prefix i) := by
  obtain ⟨ri, -, -, hi⟩ := act_inv hinv h
  exact hi

/-- **A lookup of a server's store key** (`set_in`): a tuple with the key of its instance. -/
theorem lookup_sl {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {sl v : Bytes}
    (hs : slOk sl trP) (hact : ActionAt trP.erase t (LAction.user (Action.IsIn sl v))) : tupOk sl v trP := by
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ t hact
  rcases ins_inv hinv h2 with ⟨-, ht⟩ | ⟨hy, -⟩
  · exact tupOk_later (Trace.prefix_le trP t2) ht
  · exact (sl_not_yl (Trace.prefix_le trP t2) hy hs).elim

/-- **A lookup of a Yubikey's store key** (`set_in`): a publishable counter. -/
theorem lookup_yl {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {yl v : Bytes}
    (hy : ylOk yl trP) (hact : ActionAt trP.erase t (LAction.user (Action.IsIn yl v))) : v.Publishable trP := by
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ t hact
  rcases ins_inv hinv h2 with ⟨hs, -⟩ | ⟨-, hv⟩
  · exact (yl_not_sl (Trace.prefix_le trP t2) hs hy).elim
  · exact pub_later (Trace.prefix_le trP t2) hv

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A rule that passes its state on: premise 0's invariant gives each conclusion's (or the
    conclusion's is trivial), and the rule has no actions with invariants and no outputs. -/
local macro "sapic_pass " r:ident : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [$r:ident]⟩⟩
  rule_concs $r
  all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

set_option hygiene false in
/-- A rule with one action, whose invariant `e` proves from premise 0's invariant `h`, and that
    passes its state on. -/
local macro "sapic_act " r:ident e:term : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ => ⟨?_, by simp [$r:ident]⟩⟩
  · simp only [$r:ident, List.mem_singleton] at ha
    subst ha
    exact $e
  · rule_concs $r
    all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

theorem yk_sl {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : slOk SL tr := h.1.1.1.1.1
theorem yk_yl {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : ylOk YL tr := h.1.1.1.1.2.1
theorem yk_L {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : L.Publishable tr := h.1.1.1.1.2.2
theorem yk_link {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : Link L SL tr.erase := h.1.1.1.2
theorem yk_k {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : kOk SL k tr := h.1.1.2
theorem yk_sid {L SL YL k sid : Bytes} {tr : ProofTrace} (h : yk L SL YL k sid tr) : sid.Publishable tr := h.1.2

theorem fresh_pub {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

theorem init_ok : RuleInv Init (L0 _) := ⟨by rule_triv Init⟩
theorem p_0__ok : RuleInv p_0_ (L0 _) := ⟨by rule_triv p_0_⟩
theorem p_1__ok : RuleInv p_1_ (L0 _) := ⟨by rule_triv p_1_⟩

/-! ### The instance: store keys and identity -/

theorem newSL_ok : RuleInv newSLpid_0_1 (fun _ _ => (fun _ => Label.secret, slU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newSLpid_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newSLpid_0_1]⟩⟩
  rule_concs newSLpid_0_1
  exact lift3 hle (hfr 0 (by decide))⟩

theorem newSC_ok : RuleInv newStateChannelchannel_0_11 (L0 _) := ⟨by sapic_pass newStateChannelchannel_0_11⟩

theorem newYL_ok : RuleInv newYLpid_0_111 (fun _ _ => (fun _ => Label.secret, ylU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : slOk σ.«SL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newYLpid_0_111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newYLpid_0_111]⟩⟩
  rule_concs newYLpid_0_111
  exact ⟨lift3 hle h, lift3 hle (hfr 0 (by decide))⟩⟩

theorem newSC1_ok : RuleInv newStateChannelchannel_0_1111 (L0 _) := ⟨by sapic_pass newStateChannelchannel_0_1111⟩

theorem newL_ok : RuleInv newLpid_0_11111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : slOk σ.«SL_pid.1» tr ∧ ylOk σ.«YL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newLpid_0_11111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newLpid_0_11111]⟩⟩
  rule_concs newLpid_0_11111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨lift3 hle h.1, lift3 hle h.2, fresh_pub hi hl⟩⟩

theorem outL_ok : RuleInv outLpid_0_111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : base σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outLpid_0_111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outLpid_0_111111
    exact base_later hle h
  · intro m hm
    simp only [outLpid_0_111111, List.mem_singleton] at hm
    subst hm
    exact (base_later hle h).2.2⟩

theorem p_0_1111111_ok : RuleInv p_0_1111111 (L0 _) := ⟨by sapic_pass p_0_1111111⟩

/-- `!Semistate_11111111(…, L_pid, SL_pid, …)` is read: it is stored (`Link`). -/
theorem p_1_1111111_ok : RuleInvR P p_1_1111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h : base σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  obtain ⟨u, rfl⟩ : ∃ u, hs = [u] := by
    match hs, hlen with
    | [u], _ => exact ⟨u, rfl⟩
  have hu := hst (Prem.persistent (LFact.user (Fact.Semistate_11111111 σ.StateChannel σ.«L_pid.1» σ.«SL_pid.1»
    σ.«StateChannel.1» σ.«YL_pid.1»)), u) (by simp [p_1_1111111])
  simp only [p_1_1111111, Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, p_1_1111111, ActInv.inv], fun tr' hle _ _ _ => ⟨?_, by simp [p_1_1111111]⟩⟩
  rule_concs p_1_1111111
  exact ⟨base_later hle h, Link.later (Trace.erase.mono _ _ hle) ⟨_, _, _, _, hu⟩⟩⟩

theorem p_0_11111111_ok : RuleInv p_0_11111111 (L0 _) := ⟨by sapic_pass p_0_11111111⟩

/-! ### The server -/

theorem server_ok : RuleInv ServerSLpidLpid_0_111111111 (L0 _) := ⟨by sapic_pass ServerSLpidLpid_0_111111111⟩

theorem inOtp_ok : RuleInv inLpidnoncesencsecretidtcnprk_0_1111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : baseL σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«L_pid.1», σ.«nonce.1», senc(⟪σ.«secretid.1», σ.«tc.1», σ.«npr.1»⟫, σ.«k.1»)⟫))
    (by simp [inLpidnoncesencsecretidtcnprk_0_1111111111])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, inLpidnoncesencsecretidtcnprk_0_1111111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inLpidnoncesencsecretidtcnprk_0_1111111111]⟩⟩
  rule_concs inLpidnoncesencsecretidtcnprk_0_1111111111
  have h' := baseL_later hle h
  exact ⟨h'.1.1, h'.2, pub_later hle (tuple_args_publishable sig_known rfl h2 (by simp) _ (by simp))⟩⟩

theorem lockSL_ok : RuleInv lockSLpid_0_11111111111 (L0 _) := ⟨by sapic_pass lockSLpid_0_11111111111⟩

/-- **`lookup SL_pid as tuple`** (`set_in`): a tuple with the key of the instance. -/
theorem lookupSL_ok : RuleInvR P lookupSLpidastuple_0_111111111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h : srv0 σ.«L_pid.1» σ.«SL_pid.1» σ.«k.1» σ.«secretid.1» σ.«tc.1» σ.«npr.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupSLpidastuple_0_111111111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupSLpidastuple_0_111111111111]⟩⟩
  rule_concs lookupSLpidastuple_0_111111111111
  have h' := srv0_later hle h
  exact ⟨h', lookup_sl hinv' hP h'.1 (actionAt_of_loggedAt hlog (by simp [lookupSLpidastuple_0_111111111111]))⟩⟩

theorem lookupSL1_ok : RuleInv lookupSLpidastuple_1_111111111111 (L0 _) := ⟨by rule_triv lookupSLpidastuple_1_111111111111⟩
theorem inotc_ok : RuleInv inotc_0_1111111111111 (L0 _) := ⟨by sapic_pass inotc_0_1111111111111⟩

/-- **`if tuple = <secretid, k, otc>`** (`predicate_eq`): `k` is the key of the instance, so the
    `senc(<secretid, tc, npr>, k)` that the server received is honest (the key is secret): the
    Yubikey of the instance (`SemiUniq`) pressed its button with `tc`, after its initialisation. -/
theorem ifTuple_ok : RuleInvR P iftuplesecretidkotc_0_11111111111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h : srv0 σ.«L_pid.1» σ.«SL_pid.1» σ.«k.1» σ.«secretid.1» σ.«tc.1» σ.«npr.1» tr ∧
      tupOk σ.«SL_pid.1» σ.«tuple.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, iftuplesecretidkotc_0_11111111111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [iftuplesecretidkotc_0_11111111111111]⟩⟩
  rule_concs iftuplesecretidkotc_0_11111111111111
  have he : σ.«tuple.1» = ⟪σ.«secretid.1», σ.«k.1», σ.«otc.1»⟫ :=
    hP.2.1 _ _ _ (actionAt_of_loggedAt hlog (by simp [iftuplesecretidkotc_0_11111111111111]))
  obtain ⟨hsl, hlink, hc⟩ := srv0_later hle h.1
  obtain ⟨sid', k', c', ht, hk⟩ := tupOk_later hle h.2
  rw [he] at ht
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj ht
  rw [hsenc] at hc
  obtain ⟨-, hok | ⟨-, hkp⟩⟩ := senc_inv hc
  · have hu := usage_of hk.2.1 hk.2.2
    have hpred : AppPreds.encPredK σ.«k.1» (σ.«k.1».usage tr') ⟪σ.«secretid.1», σ.«tc.1», σ.«npr.1»⟫ tr' := hok.2
    obtain ⟨L', sid'', tc', npr', hm, hlink', hyp, hyi⟩ := hpred _ hu
    obtain ⟨rfl, rfl, -⟩ := tuple3_inj hm
    obtain ⟨a, b, c, hs1⟩ := hlink
    obtain ⟨a', b', c', hs2⟩ := hlink'
    have hL : σ.«L_pid.1» = L' := hP.2.2 _ _ _ _ _ _ _ _ _ hs1 hs2
    subst hL
    exact ⟨hsl, hk, he, hyp, hyi⟩
  · have hf := hkp.2
    rw [hk.2.1] at hf
    exact (secret_not_pub hf).elim⟩

theorem ifTuple1_ok : RuleInv iftuplesecretidkotc_1_11111111111111 (L0 _) := ⟨by rule_triv iftuplesecretidkotc_1_11111111111111⟩
theorem ifSmaller_ok : RuleInv ifSmallerotctc_0_111111111111111 (L0 _) := ⟨by sapic_pass ifSmallerotctc_0_111111111111111⟩
theorem ifSmaller1_ok : RuleInv ifSmallerotctc_1_111111111111111 (L0 _) := ⟨by rule_triv ifSmallerotctc_1_111111111111111⟩

theorem initStuff_ok : RuleInv eventInitStuffLpidsecretidktupleotctc_0_1111111111111111 (L0 _) :=
  ⟨by sapic_act eventInitStuffLpidsecretidktupleotctc_0_1111111111111111 ⟨h.2.2.1, h.2.2.2.2⟩⟩

theorem login_ok : RuleInv eventLoginLpidktc_0_11111111111111111 (L0 _) :=
  ⟨by sapic_act eventLoginLpidktc_0_11111111111111111 (let ⟨j, hj⟩ := h.2.2.2.1; ⟨j, _, hj⟩)⟩

theorem insertSL_ok : RuleInv insertSLpidsecretidktc_0_111111111111111111 (L0 _) :=
  ⟨by sapic_act insertSLpidsecretidktc_0_111111111111111111 (.inl ⟨h.1, _, _, _, rfl, h.2.1⟩)⟩

theorem unlockSL_ok : RuleInv unlockSLpid_0_1111111111111111111 (L0 _) := ⟨by rule_triv unlockSLpid_0_1111111111111111111⟩
theorem p_0_11111111111111111111_ok : RuleInv p_0_11111111111111111111 (L0 _) := ⟨by rule_triv p_0_11111111111111111111⟩
theorem p_0_1111111111111112_ok : RuleInv p_0_1111111111111112 (L0 _) := ⟨by rule_triv p_0_1111111111111112⟩
theorem p_0_111111111111112_ok : RuleInv p_0_111111111111112 (L0 _) := ⟨by rule_triv p_0_111111111111112⟩
theorem p_0_1111111111112_ok : RuleInv p_0_1111111111112 (L0 _) := ⟨by rule_triv p_0_1111111111112⟩

/-! ### The initialisation -/

theorem newk_ok : RuleInv newk_0_111111112 (fun σ _ => (fun _ => Label.secret, keyUsage σ.«SL_pid.1»)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : baseL σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newk_0_111111112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_111111112]⟩⟩
  rule_concs newk_0_111111112
  exact ⟨baseL_later hle h, lift3 hle (hfr 0 (by decide))⟩⟩

theorem sec_ok : RuleInv eventSeck_0_1111111121 (L0 _) := ⟨by sapic_pass eventSeck_0_1111111121⟩

theorem newsid_ok : RuleInv newsecretid_0_11111111211 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : kst σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newsecretid_0_11111111211, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [newsecretid_0_11111111211]⟩⟩
  rule_concs newsecretid_0_11111111211
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨kst_later hle h, fresh_pub hi hl⟩⟩

theorem insertSL0_ok : RuleInv insertSLpidsecretidkzero_0_111111112111 (L0 _) :=
  ⟨by sapic_act insertSLpidsecretidkzero_0_111111112111 (.inl ⟨h.1.1.1.1, _, _, _, rfl, h.1.2⟩)⟩

theorem insertYL0_ok : RuleInv insertYLpidonezero_0_1111111121111 (L0 _) :=
  ⟨by sapic_act insertYLpidonezero_0_1111111121111
    (.inr ⟨h.1.1.1.2.1, union_pub (pub_publishable _ _) (pub_publishable _ _)⟩)⟩

theorem yubiInit_ok : RuleInv eventYubiInitLpidsecretidk_0_11111111211111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : sst σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, eventYubiInitLpidsecretidk_0_11111111211111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [eventYubiInitLpidsecretidk_0_11111111211111]⟩⟩
  rule_concs eventYubiInitLpidsecretidk_0_11111111211111
  exact ⟨sst_later hle h, actionAt_of_logged hlog (a := Action.YubiInit σ.«L_pid.1» σ.«secretid.2» σ.«k.2»)
    (by simp [eventYubiInitLpidsecretidk_0_11111111211111])⟩⟩

theorem p_0_111111112111111_ok : RuleInv p_0_111111112111111 (L0 _) := ⟨by sapic_pass p_0_111111112111111⟩
theorem p_1_111111112111111_ok : RuleInv p_1_111111112111111 (L0 _) := ⟨by sapic_pass p_1_111111112111111⟩
theorem yubikey_ok : RuleInv YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111 (L0 _) :=
  ⟨by sapic_pass YubikeyLpidYLpidSLpidsecretidk_0_1111111121111111⟩
theorem p_0_11111111211111111_ok : RuleInv p_0_11111111211111111 (L0 _) := ⟨by sapic_pass p_0_11111111211111111⟩
theorem p_1_11111111211111111_ok : RuleInv p_1_11111111211111111 (L0 _) := ⟨by sapic_pass p_1_11111111211111111⟩
theorem p_0_111111112111111111_ok : RuleInv p_0_111111112111111111 (L0 _) := ⟨by sapic_pass p_0_111111112111111111⟩

/-! ### Plugging the Yubikey in -/

theorem lockYL1_ok : RuleInv lockYLpid_0_1111111121111111111 (L0 _) := ⟨by sapic_pass lockYLpid_0_1111111121111111111⟩

/-- `lookup YL_pid as sc` (`set_in`): a publishable counter. -/
theorem lookupYL1_ok : RuleInvR P lookupYLpidassc_0_11111111211111111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h : yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupYLpidassc_0_11111111211111111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupYLpidassc_0_11111111211111111111]⟩⟩
  rule_concs lookupYLpidassc_0_11111111211111111111
  have h' := yk_later hle h
  exact ⟨h', lookup_yl hinv' hP (yk_yl h') (actionAt_of_loggedAt hlog (by simp [lookupYLpidassc_0_11111111211111111111]))⟩⟩

theorem lookupYL1n_ok : RuleInv lookupYLpidassc_1_11111111211111111111 (L0 _) :=
  ⟨by rule_triv lookupYLpidassc_1_11111111211111111111⟩
theorem insc1_ok : RuleInv insc_0_111111112111111111111 (L0 _) := ⟨by sapic_pass insc_0_111111112111111111111⟩

theorem insertYL1_ok : RuleInv insertYLpidonesc_0_1111111121111111111111 (L0 _) :=
  ⟨by sapic_act insertYLpidonesc_0_1111111121111111111111 (.inr ⟨yk_yl h.1, union_pub (pub_publishable _ _) h.2⟩)⟩

theorem unlockYL1_ok : RuleInv unlockYLpid_0_11111111211111111111111 (L0 _) :=
  ⟨by rule_triv unlockYLpid_0_11111111211111111111111⟩
theorem p_0_111111112111111111111111_ok : RuleInv p_0_111111112111111111111111 (L0 _) :=
  ⟨by rule_triv p_0_111111112111111111111111⟩
theorem p_0_111111112111111111112_ok : RuleInv p_0_111111112111111111112 (L0 _) := ⟨by rule_triv p_0_111111112111111111112⟩

/-! ### Pressing the button -/

theorem lockYL2_ok : RuleInv lockYLpid_0_1111111121111111112 (L0 _) := ⟨by sapic_pass lockYLpid_0_1111111121111111112⟩

/-- `lookup YL_pid as tc` (`set_in`): a publishable counter. -/
theorem lookupYL2_ok : RuleInvR P lookupYLpidastc_0_11111111211111111121 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h : yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupYLpidastc_0_11111111211111111121, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupYLpidastc_0_11111111211111111121]⟩⟩
  rule_concs lookupYLpidastc_0_11111111211111111121
  have h' := yk_later hle h
  exact ⟨h', lookup_yl hinv' hP (yk_yl h') (actionAt_of_loggedAt hlog (by simp [lookupYLpidastc_0_11111111211111111121]))⟩⟩

theorem lookupYL2n_ok : RuleInv lookupYLpidastc_1_11111111211111111121 (L0 _) :=
  ⟨by rule_triv lookupYLpidastc_1_11111111211111111121⟩
theorem insc2_ok : RuleInv insc_0_111111112111111111211 (L0 _) := ⟨by sapic_pass insc_0_111111112111111111211⟩

theorem newnonce_ok : RuleInv newnonce_0_1111111121111111112111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr ∧ σ.«tc.2».Publishable tr :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newnonce_0_1111111121111111112111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [newnonce_0_1111111121111111112111]⟩⟩
  rule_concs newnonce_0_1111111121111111112111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨yk_later hle h.1, pub_later hle h.2, fresh_pub hi hl⟩⟩

theorem newnpr_ok : RuleInv newnpr_0_11111111211111111121111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr ∧ σ.«tc.2».Publishable tr ∧
      σ.«nonce.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newnpr_0_11111111211111111121111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [newnpr_0_11111111211111111121111]⟩⟩
  rule_concs newnpr_0_11111111211111111121111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨yk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2, fresh_pub hi hl⟩⟩

theorem yubiPress_ok : RuleInv eventYubiPressLpidsecretidktc_0_111111112111111111211111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr ∧ σ.«tc.2».Publishable tr ∧
      σ.«nonce.2».Publishable tr ∧ σ.«npr.2».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, eventYubiPressLpidsecretidktc_0_111111112111111111211111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventYubiPressLpidsecretidktc_0_111111112111111111211111]⟩⟩
  rule_concs eventYubiPressLpidsecretidktc_0_111111112111111111211111
  exact ⟨⟨yk_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩,
    actionAt_of_logged hlog (a := Action.YubiPress σ.«L_pid.1» σ.«secretid.2» σ.«k.2» σ.«tc.2»)
      (by simp [eventYubiPressLpidsecretidktc_0_111111112111111111211111])⟩⟩

/-- **`out(<L_pid, nonce, senc(<secretid, tc, npr>, k)>)`**: an honest encryption under the key of
    the instance, after `YubiPress` and `YubiInit`. -/
theorem outOtp_ok : RuleInv outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : (yk σ.«L_pid.1» σ.«SL_pid.1» σ.«YL_pid.1» σ.«k.2» σ.«secretid.2» tr ∧ σ.«tc.2».Publishable tr ∧
      σ.«nonce.2».Publishable tr ∧ σ.«npr.2».Publishable tr) ∧
      ∃ i, ActionAt tr.erase i (LAction.user (Action.YubiPress σ.«L_pid.1» σ.«secretid.2» σ.«k.2» σ.«tc.2»)) :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111
    exact ⟨yk_yl (yk_later hle h.1.1), pub_later hle h.1.2.1⟩
  · intro o ho
    simp only [outLpidnoncesencsecretidtcnprk_0_1111111121111111112111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨⟨hy, htc, hn, hnpr⟩, hyp⟩ := h
    have hy' := yk_later hle hy
    have hk := yk_k hy'
    have hm := tuple3_pub (yk_sid hy') (pub_later hle htc) (pub_later hle hnpr)
    refine tuple3_pub (yk_L hy') (pub_later hle hn) ?_
    rw [hsenc]
    refine senc_publishable hm.1 hk.1 (.inl ⟨by rw [hk.2.1]; exact fun trL _ hc => (Label.not_isCorrupt_secret trL hc).elim, ?_⟩)
    intro sl hu
    rw [usage_of hk.2.1 hk.2.2] at hu
    obtain rfl := keyUsage_inj hu
    exact ⟨_, _, _, _, rfl, yk_link hy', act_later hle hyp, hy'.2⟩⟩

theorem insertYL2_ok : RuleInv insertYLpidonetc_0_11111111211111111121111111 (L0 _) :=
  ⟨by sapic_act insertYLpidonetc_0_11111111211111111121111111 (.inr ⟨h.1, union_pub (pub_publishable _ _) h.2⟩)⟩

theorem unlockYL2_ok : RuleInv unlockYLpid_0_111111112111111111211111111 (L0 _) :=
  ⟨by rule_triv unlockYLpid_0_111111112111111111211111111⟩
theorem p_0_1111111121111111112111111111_ok : RuleInv p_0_1111111121111111112111111111 (L0 _) :=
  ⟨by rule_triv p_0_1111111121111111112111111111⟩
theorem p_0_111111112111111111212_ok : RuleInv p_0_111111112111111111212 (L0 _) := ⟨by rule_triv p_0_111111112111111111212⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toR⟩
  · exact ⟨_, p_0__ok.toR⟩
  · exact ⟨_, p_1__ok.toR⟩
  · exact ⟨_, newSL_ok.toR⟩
  · exact ⟨_, newSC_ok.toR⟩
  · exact ⟨_, newYL_ok.toR⟩
  · exact ⟨_, newSC1_ok.toR⟩
  · exact ⟨_, newL_ok.toR⟩
  · exact ⟨_, outL_ok.toR⟩
  · exact ⟨_, p_0_1111111_ok.toR⟩
  · exact ⟨_, p_1_1111111_ok⟩
  · exact ⟨_, p_0_11111111_ok.toR⟩
  · exact ⟨_, server_ok.toR⟩
  · exact ⟨_, inOtp_ok.toR⟩
  · exact ⟨_, lockSL_ok.toR⟩
  · exact ⟨_, lookupSL_ok⟩
  · exact ⟨_, lookupSL1_ok.toR⟩
  · exact ⟨_, inotc_ok.toR⟩
  · exact ⟨_, ifTuple_ok⟩
  · exact ⟨_, ifTuple1_ok.toR⟩
  · exact ⟨_, ifSmaller_ok.toR⟩
  · exact ⟨_, ifSmaller1_ok.toR⟩
  · exact ⟨_, initStuff_ok.toR⟩
  · exact ⟨_, login_ok.toR⟩
  · exact ⟨_, insertSL_ok.toR⟩
  · exact ⟨_, unlockSL_ok.toR⟩
  · exact ⟨_, p_0_11111111111111111111_ok.toR⟩
  · exact ⟨_, p_0_1111111111111112_ok.toR⟩
  · exact ⟨_, p_0_111111111111112_ok.toR⟩
  · exact ⟨_, p_0_1111111111112_ok.toR⟩
  · exact ⟨_, newk_ok.toR⟩
  · exact ⟨_, sec_ok.toR⟩
  · exact ⟨_, newsid_ok.toR⟩
  · exact ⟨_, insertSL0_ok.toR⟩
  · exact ⟨_, insertYL0_ok.toR⟩
  · exact ⟨_, yubiInit_ok.toR⟩
  · exact ⟨_, p_0_111111112111111_ok.toR⟩
  · exact ⟨_, p_1_111111112111111_ok.toR⟩
  · exact ⟨_, yubikey_ok.toR⟩
  · exact ⟨_, p_0_11111111211111111_ok.toR⟩
  · exact ⟨_, p_1_11111111211111111_ok.toR⟩
  · exact ⟨_, p_0_111111112111111111_ok.toR⟩
  · exact ⟨_, lockYL1_ok.toR⟩
  · exact ⟨_, lookupYL1_ok⟩
  · exact ⟨_, lookupYL1n_ok.toR⟩
  · exact ⟨_, insc1_ok.toR⟩
  · exact ⟨_, insertYL1_ok.toR⟩
  · exact ⟨_, unlockYL1_ok.toR⟩
  · exact ⟨_, p_0_111111112111111111111111_ok.toR⟩
  · exact ⟨_, p_0_111111112111111111112_ok.toR⟩
  · exact ⟨_, lockYL2_ok.toR⟩
  · exact ⟨_, lookupYL2_ok⟩
  · exact ⟨_, lookupYL2n_ok.toR⟩
  · exact ⟨_, insc2_ok.toR⟩
  · exact ⟨_, newnonce_ok.toR⟩
  · exact ⟨_, newnpr_ok.toR⟩
  · exact ⟨_, yubiPress_ok.toR⟩
  · exact ⟨_, outOtp_ok.toR⟩
  · exact ⟨_, insertYL2_ok.toR⟩
  · exact ⟨_, unlockYL2_ok.toR⟩
  · exact ⟨_, p_0_1111111121111111112111111111_ok.toR⟩
  · exact ⟨_, p_0_111111112111111111212_ok.toR⟩

/-! ## The lemmas -/

/-- Every trace that the lemmas quantify over has a proof trace with the invariant. -/
theorem invariant_of {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr)
    (hres : Restrictions tr) : ∃ trP : ProofTrace, trP.erase = tr ∧ trP.Invariant :=
  invariant_of_restricted rules P P_closed rules_ok tr h ⟨hres.2.2.2.1, hres.2.2.2.2.2.1, semiUniq h hlin⟩

/-- **`one_count_foreach_login`**: `Login(pid, k, x)` records the earlier `YubiPress(pid, sid, k, x)`. -/
theorem one_count_foreach_login_proof : one_count_foreach_login := by
  intro tr h hlin hres pid k x t2 hl
  obtain ⟨trP, rfl, hinv⟩ := invariant_of h hlin hres
  obtain ⟨ri, -, -, j, sid, hj⟩ := act_inv hinv hl
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, sid, hj', hlt⟩

/-- **`init_server`**: `InitStuff(pid, sid, k, tuple, otc, tc)` records `tuple = <sid, k, otc>` and the
    earlier `YubiInit(pid, sid, k)`. -/
theorem init_server_proof : init_server := by
  intro tr h hlin hres pid sid k tuple otc tc i hi
  obtain ⟨trP, rfl, hinv⟩ := invariant_of h hlin hres
  obtain ⟨ri, -, -, he, j, hj⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨he, j, hj', hlt⟩

/-- **`injective_correspondance`**: `one_count_foreach_login`, and `no_replay`
    (`Distribution/examples/sapic/fast/Yubikey/Yubikey/SapicRYubikeyProofs.lean`). -/
theorem injective_correspondance_proof : injective_correspondance := by
  intro tr h hlin hres pid k x t2 hl
  exact ⟨one_count_foreach_login_proof tr h hlin hres pid k x t2 hl, fun t3 h3 =>
    Classical.byContradiction fun hne => no_replay_proof tr h hlin hres ⟨t3, t2, pid, k, x, ⟨h3, hl⟩, hne⟩⟩

end Yubikey
