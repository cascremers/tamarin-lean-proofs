/-
  Design document §16 (D70): the lemma `injective_agree` of `examples/classic/TLS_Handshake.spthy`,
  proven with Bob DyLean's methodology, without hypotheses. The labels are those of
  `Distribution/examples/classic/TLS_Handshake/TLSHandshakeProofs.lean` (`session_key_secrecy`), with an encryption predicate: an
  encrypted `<'33', sid, MS, nc, pc, C, ns, ps, S>` comes with the client's
  `Running(S, C, <'server', MS, Skey, Ckey>)`, an encrypted `<'4', …>` with the server's
  `Running(C, S, <'client', MS, Skey, Ckey>)`. A party that commits received such a message under a
  key derived from the pre-master secret; if that key is publishable, the pre-master secret is
  corrupt, so a long-term key of the two was revealed. Injectivity comes from the committer's state:
  the server's commit consumes the linear `St_S_1` of its fresh `ns`, the client's the `St_C_2` of its
  fresh `pms`; both are in the committed `MS = PRF(<pms, nc, ns>)`, and a state with a given fresh
  value is stored once (by the step that generated it), so two commits on the same parameters
  consume the same fact (`Linear`).

  (Built separately because `Distribution/examples/classic/TLS_Handshake/TLSHandshakeProofs.lean` sets up the same theory.)

  The client sends a fresh pre-master secret `pms` under the server's public key and signs
  `<'32', h('32', ns, S, pms)>`; both sides derive their keys `h(<'serverKey', nc, ns, MS>)` and
  `h(<'clientKey', nc, ns, MS>)` from `MS = PRF(<pms, nc, ns>)`. The labels and predicates:
  * a long-term key of `A` is corrupt once `RevLtk(A)` is logged; its usage names `A`;
  * `pms` is known to its client and server (`pmsLabel C S`);
  * the signature predicate of `X`'s key: a signed `<'32', h(<'32', ns, S, pms>)>` has a `pms`
    with the label `pmsLabel X S`.
  A session key's label is corrupt only if `pms`'s is (hashes, `PRF` and tuples have the meet of
  their arguments' labels). The server's keys come from the `pms` that the client's signature
  vouches for, once the restriction `Eq(verify(…), true)` holds (a condition of the action
  invariant); the client's from its own `pms`.
-/
import Distribution.examples.classic.TLS_Handshake.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace TLS_Handshake

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `RevLtk(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevLtk A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "TLSLtk", tag := "", data := some A }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- The pre-master secret of `C` and `S`. -/
def pmsLabel (C S : Bytes) : Label := (ltkLabel C).join (ltkLabel S)

/-- `A` logged `Running(A, B, <role, MS, Skey, Ckey>)` for the keys derived from `MS`. -/
def runOk (role A B MS nc ns : Bytes) (trL : ExecTrace) : Prop :=
  ∃ j, ActionAt trL j (LAction.user (Action.Running A B ⟪role, MS,
    h(⟪pub "serverKey", nc, ns, MS⟫), h(⟪pub "clientKey", nc, ns, MS⟫)⟫))

theorem runOk_later {role A B MS nc ns : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2)
    (h : runOk role A B MS nc ns tr1) : runOk role A B MS nc ns tr2 :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- The encryption predicate: the client's message `'33'` and the server's message `'4'` come
    with their senders' `Running`. -/
def encOk' (m : Bytes) (trL : ExecTrace) : Prop :=
  (∀ sid MS nc pc C ns ps S, m = ⟪pub "33", sid, MS, nc, pc, C, ns, ps, S⟫ →
    runOk (pub "server") S C MS nc ns trL) ∧
  (∀ sid MS nc pc C ns ps S, m = ⟪pub "4", sid, MS, nc, pc, C, ns, ps, S⟫ →
    runOk (pub "client") C S MS nc ns trL)

instance preds : AppPreds where
  encPred _ m tr := encOk' m tr.erase
  signPred u m tr := ∀ X, u = ltkUsage X → ∀ ns S pms,
    m = ⟪pub "32", node "h" [⟪pub "32", ns, S, pms⟫]⟫ →
    pms.WellFormed tr ∧ pms.label tr = pmsLabel X S
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ _ m tr1 tr2 _ hle h
    have he := Trace.erase.mono tr1 tr2 hle
    exact ⟨fun sid MS nc pc C ns ps S hm => runOk_later he (h.1 sid MS nc pc C ns ps S hm),
      fun sid MS nc pc C ns ps S hm => runOk_later he (h.2 sid MS nc pc C ns ps S hm)⟩
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX ns S pms hm
    obtain ⟨hwf, hl⟩ := h X hX ns S pms hm
    exact ⟨Bytes.WellFormed.mono pms tr1 tr2 hle hwf, by rw [← Bytes.label.mono pms tr1 tr2 hle hwf]; exact hl⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .St_C_1 C nc sid pc => C.Publishable tr ∧ nc.Publishable tr ∧ sid.Publishable tr ∧ pc.Publishable tr
    | .St_S_1 S C sid nc pc ns ps => S.Publishable tr ∧ C.Publishable tr ∧ sid.Publishable tr ∧
        nc.Publishable tr ∧ pc.Publishable tr ∧ ns.Publishable tr ∧ ps.Publishable tr
    | .St_C_2 S C _ _ _ _ _ pms => pms.Invariant tr ∧ pms.label tr = pmsLabel C S
  inv_later := by
    intro f tr1 tr2 hle h
    have P := fun x hx => Bytes.Publishable.mono_fast x tr1 tr2 hle hx
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | St_C_1 C nc sid pc => exact ⟨P _ h.1, P _ h.2.1, P _ h.2.2.1, P _ h.2.2.2⟩
    | St_S_1 S C sid nc pc ns ps =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨P _ h1, P _ h2, P _ h3, P _ h4, P _ h5, P _ h6, P _ h7⟩
    | St_C_2 S C _ _ _ _ _ pms =>
      exact ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
        by rw [← Bytes.label.mono pms tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

/-- The session keys of `C` and `S` are corrupt only if their pre-master secret is. -/
def keysOk (S C kS kC : Bytes) (tr : ProofTrace) : Prop :=
  kS.Invariant tr ∧ kC.Invariant tr ∧ ∀ trL, tr.erase ≤ trL →
    ((kS.label tr).IsCorrupt trL ∨ (kC.label tr).IsCorrupt trL) → (pmsLabel C S).IsCorrupt trL

/-- `SessionKeys(S, C, kS, kC)`: once the step's `Eq` checks hold, the keys are corrupt only if
    the pre-master secret of `C` and `S` is. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SessionKeys S C kS kC => (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) → keysOk S C kS kC tr
    | .Commit A B params => (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
        (∃ j, ActionAt tr.erase j (LAction.user (Action.Running A B params))) ∨
        (∃ r, ActionAt tr.erase r (LAction.user (Action.RevLtk A))) ∨
        ∃ r, ActionAt tr.erase r (LAction.user (Action.RevLtk B))
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-- A message with a tag other than `'33'` and `'4'` satisfies the encryption predicate. -/
theorem encOk'_tag {s : String} {x : Bytes} {xs : List Bytes} {trL : ExecTrace} (h1 : s ≠ "33") (h2 : s ≠ "4") :
    encOk' (tuple sig (pub s :: x :: xs)) trL :=
  ⟨fun _ _ _ _ _ _ _ _ hm => absurd (tuple_head hm) (pub_ne h1),
    fun _ _ _ _ _ _ _ _ hm => absurd (tuple_head hm) (pub_ne h2)⟩

/-! ## The rules keep the invariant -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)
theorem eprf (xs : List Bytes) : app sig "PRF" xs = node "PRF" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem etrue : true() = node "true" [] :=
  app_reserved sig_known (by simp [Semantics.Signature.dhSyms]) (by decide) (by decide)

theorem prf_role : AppRoles.role "PRF" = none := by decide
theorem prf_priv : AppRoles.priv "PRF" = false := by decide

theorem prf_shape (x : Bytes) : shape "PRF" [x] = .other := by
  unfold shape
  simp [reserved, destructors, Semantics.Signature.dhSyms, prf_role, prf_priv]

/-- `PRF(x)` has `x`'s label (met with the public label). -/
theorem prf_corrupt {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((node "PRF" [x]).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [node_label] at h
  unfold labelRule at h
  simp only [show ¬ ("PRF" ∈ destructors ∨ "PRF" = "pk") from by decide, ↓reduceIte, prf_shape] at h
  simp only [List.foldr_cons, List.foldr_nil, Label.isCorrupt_meet] at h
  exact h.1

theorem prf_inv {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr) : (node "PRF" [x]).Invariant tr :=
  node_Invariant_other (prf_shape x) (by simpa using h)

/-- A hash has its argument's label (the commitment predicate is `False`). -/
theorem h_corrupt {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((node "h" [x]).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL := by
  rw [node_label] at h
  unfold labelRule at h
  simp only [show ¬ ("h" ∈ destructors ∨ "h" = "pk") from by decide, ↓reduceIte, shape_hash_eq,
    Label.isCorrupt_join] at h
  rcases h with (h | h) | h
  · exact h.elim
  · exact h
  · exact (Label.not_isCorrupt_secret _ h).elim

theorem h_inv {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant _ _ _).2 ⟨by simpa using h, by rw [shape_hash_eq]; exact fun h => False.elim h⟩

/-- A session key `h(<tag, nc, ns, PRF(<pms, nc, ns>)>)` is corrupt only if `pms` is. -/
theorem key_corrupt {tag nc ns pms : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((node "h" [⟪tag, nc, ns, node "PRF" [⟪pms, nc, ns⟫]⟫]).label tr).IsCorrupt trL) :
    (pms.label tr).IsCorrupt trL := by
  have h1 := tuple_corrupt sig_known rfl (h_corrupt h) (node "PRF" [⟪pms, nc, ns⟫]) (by simp)
  exact tuple_corrupt sig_known rfl (prf_corrupt h1) pms (by simp)

/-- A session key's invariant. -/
theorem key_inv {tag nc ns pms : Bytes} {tr : ProofTrace} (ht : tag.Invariant tr) (hnc : nc.Invariant tr)
    (hns : ns.Invariant tr) (hp : pms.Invariant tr) :
    (node "h" [⟪tag, nc, ns, node "PRF" [⟪pms, nc, ns⟫]⟫]).Invariant tr := by
  refine h_inv (tuple_Invariant sig_known rfl (by simp) ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨ht, hnc, hns, prf_inv (tuple_Invariant sig_known rfl (by simp) ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hp, hnc, hns⟩

/-- A session key with an honest pre-master secret. -/
theorem keys_of_pms {S C nc ns pms : Bytes} {tr : ProofTrace} (hnc : nc.Invariant tr) (hns : ns.Invariant tr)
    (hp : pms.Invariant tr) (hl : pms.label tr = pmsLabel C S) :
    keysOk S C (node "h" [⟪pub "serverKey", nc, ns, node "PRF" [⟪pms, nc, ns⟫]⟫])
      (node "h" [⟪pub "clientKey", nc, ns, node "PRF" [⟪pms, nc, ns⟫]⟫]) tr := by
  refine ⟨key_inv (pub_publishable _ _).1 hnc hns hp, key_inv (pub_publishable _ _).1 hnc hns hp, ?_⟩
  intro trL _ h
  rw [← hl]
  rcases h with h | h
  · exact key_corrupt h
  · exact key_corrupt h

/-- The encryption of a message that holds `MS` under a key derived from it is honest. -/
theorem enc_flow {tag' nc ns pms : Bytes} {xs : List Bytes} {tr : ProofTrace}
    (hxs : ∀ a ∈ xs, a = node "PRF" [⟪pms, nc, ns⟫] ∨ a.Publishable tr) (hne : xs ≠ []) :
    ((tuple sig xs).label tr).CanFlow
      ((node "h" [⟪tag', nc, ns, node "PRF" [⟪pms, nc, ns⟫]⟫]).label tr) tr.erase := by
  refine tuple_canFlow sig_known rfl hne ?_
  intro a ha
  rcases hxs a ha with rfl | hp
  · intro trL _ hc
    exact tuple_corrupt sig_known rfl (h_corrupt hc) _ (by simp)
  · exact publishable_canFlow hp _

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨fr[0], epk _, h0⟩
  · intro o ho
    simp only [Register_pk, List.mem_singleton] at ho
    subst ho
    rw [epk]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevLtk σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem fresh_pub {n : Nat} {fr : Vector Bytes n} {tr tr' : ProofTrace} (hle : tr ≤ tr')
    (hfr : ∀ i (hi : i < n), fr[i].Invariant tr ∧ fr[i].label tr = Label.pub ∧ fr[i].HasUsage Usage.nothing tr)
    (i : Nat) (hi : i < n) : fr[i].Publishable tr' := by
  have h := lift3 hle (hfr i hi)
  exact ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem c1_ok : RuleInv C_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  obtain ⟨hC, hpc⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, C_1], ?_⟩
  intro tr' hle _ _
  have h0 := fresh_pub hle hfr 0 (by decide)
  have h1 := fresh_pub hle hfr 1 (by decide)
  have hCp := isPub_publishable hC tr'
  have hpcp := isPub_publishable hpc tr'
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hCp, h0, h1, hpcp⟩
  · intro o ho
    simp only [C_1, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hCp, h0, h1, hpcp⟩)⟩

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, -, -, hS, hps⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.C, σ.nc, σ.sid, σ.pc⟫)) (by simp [S_1])
  simp only [Prem.fact, stateInv_In] at h1
  have hc := tuple_args_publishable sig_known rfl h1 (by simp)
  refine ⟨by simp [eventInv_mkInstance, S_1], ?_⟩
  intro tr' hle _ _
  have P := fun x hx => Bytes.Publishable.mono_fast x tr tr' hle hx
  have h0 := fresh_pub hle hfr 0 (by decide)
  have hSp := isPub_publishable hS tr'
  have hpsp := isPub_publishable hps tr'
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [S_1, List.mem_singleton] at hc'
    subst hc'
    exact ⟨hSp, P _ (hc σ.C (by simp)), P _ (hc σ.sid (by simp)), P _ (hc σ.nc (by simp)),
      P _ (hc σ.pc (by simp)), h0, hpsp⟩
  · intro o ho
    simp only [S_1, List.mem_singleton] at ho
    subst ho
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hSp, h0, P _ (hc σ.sid (by simp)), hpsp⟩)⟩

theorem c2_ok : RuleInv C_2 (fun σ _ => (fun _ => pmsLabel σ.C σ.S, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_C_1 σ.C σ.nc σ.sid σ.pc))) (by simp [C_2])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.S, σ.ns, σ.sid, σ.ps⟫)) (by simp [C_2])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))) (by simp [C_2])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.C σ.ltkC))) (by simp [C_2])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3 h4
  have hm := tuple_args_publishable sig_known rfl h2 (by simp)
  refine ⟨by simp [eventInv_mkInstance, C_2, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have P := fun x hx => Bytes.Publishable.mono_fast x tr tr' hle hx
  obtain ⟨hC, hnc, hsid, hpc⟩ := h1
  have hS := P _ (hm σ.S (by simp))
  have hns := P _ (hm σ.ns (by simp))
  have hps := P _ (hm σ.ps (by simp))
  obtain ⟨hC, hnc, hsid, hpc⟩ := (⟨P _ hC, P _ hnc, P _ hsid, P _ hpc⟩ :
    σ.C.Publishable tr' ∧ σ.nc.Publishable tr' ∧ σ.sid.Publishable tr' ∧ σ.pc.Publishable tr')
  obtain ⟨lS, hpkS, hlS⟩ := h3
  obtain ⟨hlSi, hlSl, -⟩ := lift3 hle hlS
  obtain ⟨hlCi, -, hlCu⟩ := lift3 hle h4
  obtain ⟨hpi, hpl, -⟩ := lift3 hle (hfr 0 (by decide))
  -- the encryption for the server
  have hm31 : ⟪pub "31", fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(pub_publishable _ _).1, hpi⟩)
  have haenc : (node "aenc" [⟪pub "31", fr[0]⟫, node "pk" [lS]]).Publishable tr' := by
    refine aenc_publishable hm31 hlSi (Bytes.wellFormed_of_invariant _ _ hlSi)
      (.inl ⟨?_, encOk'_tag (by decide) (by decide)⟩)
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨publishable_canFlow (pub_publishable _ _) _, ?_⟩
    rw [hpl, hlSl]
    intro trL _ hc
    simp only [pmsLabel, Label.isCorrupt_join]
    exact .inr hc
  -- the signature
  have hh32 : (node "h" [⟪pub "32", σ.ns, σ.S, fr[0]⟫]).Invariant tr' :=
    h_inv (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hns.1, hS.1, hpi⟩))
  have hsm : ⟪pub "32", node "h" [⟪pub "32", σ.ns, σ.S, fr[0]⟫]⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hh32⟩)
  have hsig : (node "sign" [⟪pub "32", node "h" [⟪pub "32", σ.ns, σ.S, fr[0]⟫]⟫, σ.ltkC]).Publishable
      tr' := by
    refine sign_publishable hsm hlCi ?_
    rcases hlCu with hu | hu
    · left
      rw [hu]
      intro X hX ns S pms he
      obtain rfl := ltkUsage_inj hX
      have he1 := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at he1
      obtain ⟨-, he2⟩ := he1
      have he2' : ⟪pub "32", σ.ns, σ.S, fr[0]⟫ = ⟪pub "32", ns, S, pms⟫ := by
        simpa using (node_inj he2).2
      have he3 := tuple_inj sig_known rfl (by simp) he2'
      simp only [List.cons.injEq, and_true] at he3
      obtain ⟨-, rfl, rfl, rfl⟩ := he3
      exact ⟨Bytes.wellFormed_of_invariant _ _ hpi, hpl⟩
    · exact .inr ⟨hlCi, hu⟩
  -- the encryption under the client's key
  have hMS : (node "PRF" [⟪fr[0], σ.nc, σ.ns⟫]).Invariant tr' :=
    prf_inv (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpi, hnc.1, hns.1⟩))
  have hsenc : (node "senc" [⟪pub "33", σ.sid, node "PRF" [⟪fr[0], σ.nc, σ.ns⟫], σ.nc, σ.pc,
      σ.C, σ.ns, σ.ps, σ.S⟫, node "h" [⟪pub "clientKey", σ.nc, σ.ns,
      node "PRF" [⟪fr[0], σ.nc, σ.ns⟫]⟫]]).Publishable tr' := by
    refine senc_publishable ?_ (key_inv (pub_publishable _ _).1 hnc.1 hns.1 hpi) (.inl ⟨?_, ?_⟩)
    · refine tuple_Invariant sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hsid.1, hMS, hnc.1, hpc.1, hC.1, hns.1, hps.1, hS.1⟩
    rotate_left
    · refine ⟨fun sid MS nc pc C ns ps S hm => ?_, fun _ _ _ _ _ _ _ _ hm => absurd (tuple_head hm) (pub_ne (by decide))⟩
      have := tuple_inj sig_known rfl (by simp) hm
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
      obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      refine ⟨j, ?_⟩
      have hr := hj (Action.Running σ.S σ.C ⟪pub "server",
        PRF(⟪fr[0], σ.nc, σ.ns⟫),
        h(⟪pub "serverKey", σ.nc, σ.ns, PRF(⟪fr[0], σ.nc, σ.ns⟫)⟫),
        h(⟪pub "clientKey", σ.nc, σ.ns, PRF(⟪fr[0], σ.nc, σ.ns⟫)⟫)⟫)
        (by simp [C_2] <;> rfl)
      simp only [eh, eprf] at hr ⊢
      exact hr
    · refine enc_flow ?_ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨.inr (pub_publishable _ _), .inr hsid, .inl trivial, .inr hnc, .inr hpc, .inr hC, .inr hns, .inr hps,
        .inr hS⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [C_2, List.mem_singleton] at hc
    subst hc
    exact ⟨hpi, hpl⟩
  · intro o ho
    simp only [C_2, List.mem_singleton] at ho
    subst ho
    simp only [eaenc, esign, esenc, eh, eprf, hpkS]
    exact tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨haenc, hsig, hsenc⟩)⟩

theorem s2_ok : RuleInv S_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_S_1 σ.S σ.C σ.sid σ.nc σ.pc σ.ns σ.ps))) (by simp [S_2])
  have h2 := hprems (Prem.linear (LFact.In ⟪aenc(⟪pub "31", σ.pms⟫, pk(σ.ltkS)),
    σ.signature, senc(⟪pub "33", σ.sid, PRF(⟪σ.pms, σ.nc, σ.ns⟫), σ.nc,
      σ.pc, σ.C, σ.ns, σ.ps, σ.S⟫, h(⟪pub "clientKey", σ.nc, σ.ns,
      PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫))⟫)) (by simp [S_2])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.C σ.pkC))) (by simp [S_2])
  simp only [Prem.fact, stateInv_user, stateInv_In, eaenc, epk, esenc, eh, eprf] at h1 h2 h3
  obtain ⟨hS, hC, hsid, hnc, hpc, hns, hps⟩ := h1
  obtain ⟨lC, hpkC, hlCi, hlCl, hlCu⟩ := h3
  have hm := tuple_args_publishable sig_known rfl h2 (by simp)
  have haenc := hm (node "aenc" [⟪pub "31", σ.pms⟫, node "pk" [σ.ltkS]]) (by simp)
  have hpi : σ.pms.Invariant tr :=
    tuple_args_Invariant sig_known rfl (aenc_inv haenc).1 σ.pms (by simp)
  have hsigp := hm σ.signature (by simp)
  have hk : (∀ x y, LAction.user (Action.Eq x y) ∈ List.map LAction.user (S_2.actions σ fr) → x = y) →
      keysOk σ.S σ.C (node "h" [⟪pub "serverKey", σ.nc, σ.ns, node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]⟫])
        (node "h" [⟪pub "clientKey", σ.nc, σ.ns, node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]⟫]) tr := by
    intro hEq
    have hv := hEq verify(σ.signature, ⟪pub "32", h(⟪pub "32", σ.ns, σ.S,
      σ.pms⟫)⟫, σ.pkC) true() (by simp [S_2])
    simp only [eh, etrue] at hv
    rcases app_verify sig_known rfl σ.signature
        ⟪pub "32", node "h" [⟪pub "32", σ.ns, σ.S, σ.pms⟫]⟫ σ.pkC with
      ⟨k, hsg, hpk, -⟩ | hst
    · rw [hpkC] at hpk
      obtain rfl : lC = k := by have := (node_inj hpk).2; simpa using this
      rw [hsg] at hsigp
      have hcor : (lC.label tr).CanFlow Label.pub tr.erase →
          keysOk σ.S σ.C (node "h" [⟪pub "serverKey", σ.nc, σ.ns, node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]⟫])
            (node "h" [⟪pub "clientKey", σ.nc, σ.ns, node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]⟫]) tr := by
        intro hp
        refine ⟨key_inv (pub_publishable _ _).1 hnc.1 hns.1 hpi, key_inv (pub_publishable _ _).1 hnc.1 hns.1 hpi, ?_⟩
        intro trL hL _
        have hc : (ltkLabel σ.C).IsCorrupt tr.erase := corrupt_of_canFlow (by rw [← hlCl]; exact hp)
        simp only [pmsLabel, Label.isCorrupt_join]
        exact .inl ((ltkLabel σ.C).isCorrupt_mono _ _ hL hc)
      rcases sign_inv hsigp with hp | hkp
      · rcases hlCu with hu | hu
        · rw [hu] at hp
          obtain ⟨-, hpl⟩ := hp σ.C rfl σ.ns σ.S σ.pms rfl
          exact keys_of_pms hnc.1 hns.1 hpi hpl
        · exact hcor hu
      · exact hcor hkp.2
    · rw [hst] at hv
      exact absurd (node_inj hv).1 (by decide)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · trivial
    · intro hEq
      show keysOk σ.S σ.C h(⟪pub "serverKey", σ.nc, σ.ns, PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫)
        h(⟪pub "clientKey", σ.nc, σ.ns, PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫) tr
      simp only [eh, eprf]
      exact hk hEq
    · trivial
    · intro hEq
      have hsenc := hm (node "senc" [⟪pub "33", σ.sid, node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫], σ.nc,
        σ.pc, σ.C, σ.ns, σ.ps, σ.S⟫, node "h" [⟪pub "clientKey", σ.nc, σ.ns,
        node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]⟫]]) (by simp)
      rcases (senc_inv hsenc).2 with ⟨-, hp⟩ | ⟨-, hkp⟩
      · obtain ⟨j, hj⟩ := hp.1 σ.sid _ σ.nc σ.pc σ.C σ.ns σ.ps σ.S rfl
        left
        refine ⟨j, ?_⟩
        simp only [eh, eprf] at hj ⊢
        exact hj
      · obtain ⟨-, -, himp⟩ := hk hEq
        have hc := himp tr.erase (Trace.le_refl _) (.inr (corrupt_of_canFlow hkp.2))
        simp only [pmsLabel, Label.isCorrupt_join] at hc
        rcases hc with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact .inr (.inr ⟨r, hr⟩)
        · exact .inr (.inl ⟨r, hr⟩)
  intro tr' hle _ hlog
  have P := fun x hx => Bytes.Publishable.mono_fast x tr tr' hle hx
  have hpi' := Bytes.Invariant.mono_fast _ tr tr' hle hpi
  have hMS : (node "PRF" [⟪σ.pms, σ.nc, σ.ns⟫]).Invariant tr' :=
    prf_inv (tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpi', (P _ hnc).1, (P _ hns).1⟩))
  refine ⟨by simp [S_2], ?_⟩
  intro o ho
  simp only [S_2, List.mem_singleton] at ho
  subst ho
  simp only [esenc, eh, eprf]
  refine senc_publishable ?_ (key_inv (pub_publishable _ _).1 (P _ hnc).1 (P _ hns).1 hpi') (.inl ⟨?_, ?_⟩)
  · refine tuple_Invariant sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(pub_publishable _ _).1, (P _ hsid).1, hMS, (P _ hnc).1, (P _ hpc).1, (P _ hC).1, (P _ hns).1,
      (P _ hps).1, (P _ hS).1⟩
  · refine enc_flow ?_ (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨.inr (pub_publishable _ _), .inr (P _ hsid), .inl trivial, .inr (P _ hnc), .inr (P _ hpc), .inr (P _ hC),
      .inr (P _ hns), .inr (P _ hps), .inr (P _ hS)⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ hm => absurd (tuple_head hm) (pub_ne (by decide)), fun sid MS nc pc C ns ps S hm => ?_⟩
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    refine ⟨j, ?_⟩
    have hr := hj (Action.Running σ.C σ.S ⟪pub "client",
      PRF(⟪σ.pms, σ.nc, σ.ns⟫),
      h(⟪pub "serverKey", σ.nc, σ.ns, PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫),
      h(⟪pub "clientKey", σ.nc, σ.ns, PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫)⟫)
      (by simp [S_2])
    simp only [eh, eprf] at hr ⊢
    exact hr⟩

theorem c3_ok : RuleInv C_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_C_2 σ.S σ.C σ.sid σ.nc σ.pc σ.ns σ.ps σ.pms))) (by simp [C_3])
  have h2 := hprems (Prem.linear (LFact.In senc(⟪pub "4", σ.sid,
    PRF(⟪σ.pms, σ.nc, σ.ns⟫), σ.nc, σ.pc, σ.C, σ.ns, σ.ps, σ.S⟫,
    h(⟪pub "serverKey", σ.nc, σ.ns, PRF(⟪σ.pms, σ.nc, σ.ns⟫)⟫)))) (by simp [C_3])
  simp only [Prem.fact, stateInv_user, stateInv_In, esenc, eh, eprf] at h1 h2
  obtain ⟨hpi, hpl⟩ := h1
  have hmi := (senc_inv h2).1
  have hnc := tuple_args_Invariant sig_known rfl hmi σ.nc (by simp)
  have hns := tuple_args_Invariant sig_known rfl hmi σ.ns (by simp)
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [C_3], by simp [C_3]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [C_3, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro _
    rcases (senc_inv h2).2 with ⟨-, hp⟩ | ⟨-, hkp⟩
    · obtain ⟨j, hj⟩ := hp.2 σ.sid _ σ.nc σ.pc σ.C σ.ns σ.ps σ.S rfl
      left
      refine ⟨j, ?_⟩
      simp only [eh, eprf] at hj ⊢
      exact hj
    · obtain ⟨-, -, himp⟩ := keys_of_pms hnc hns hpi hpl
      have hc := himp tr.erase (Trace.le_refl _) (.inl (corrupt_of_canFlow hkp.2))
      simp only [pmsLabel, Label.isCorrupt_join] at hc
      rcases hc with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact .inr (.inl ⟨r, hr⟩)
      · exact .inr (.inr ⟨r, hr⟩)
  · intro _
    simp only [eh, eprf]
    exact keys_of_pms hnc hns hpi hpl⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, c1_ok⟩
  · exact ⟨_, s1_ok⟩
  · exact ⟨_, c2_ok⟩
  · exact ⟨_, s2_ok⟩
  · exact ⟨_, c3_ok⟩

/-! ## Injectivity: a commit consumes the state of its own fresh value -/

section

variable {es : List (Entry Fact Action)}

/-- A stored `St_S_1(…, ns, …)`: from the `S_1` step whose fresh value is `ns`. -/
theorem sts1_origin (hes : ReachableE rules es) {t : Nat} {S C sid nc pc ns ps : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_S_1 S C sid nc pc ns ps)))) :
    ∃ pre σ hs, StepAt rules es pre S_1 σ hs ∧ ns = freshValue (pre.length + 0) 32 ∧
      t = pre.length + S_1.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Register_pk, Reveal_ltk, C_1, S_1, C_2, S_2, C_3] at hm; done)
  simp only [S_1, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_S_1.injEq] at hf
    exact ⟨pre, σ, hs, hstep, by (rw [← hf.2.2.2.2.2.1]; try dsimp only [C_1.nc, C_1.sid, C_2.Ckey, C_2.MS, C_2.Skey, C_2.pms, C_3.Ckey, C_3.MS, C_3.Skey, Register_pk.ltkA, S_1.ns, S_2.Ckey, S_2.MS, S_2.Skey]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩

/-- A stored `St_C_2(…, pms)`: from the `C_2` step whose fresh value is `pms`. -/
theorem stc2_origin (hes : ReachableE rules es) {t : Nat} {S C sid nc pc ns ps pms : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_C_2 S C sid nc pc ns ps pms)))) :
    ∃ pre σ hs, StepAt rules es pre C_2 σ hs ∧ pms = freshValue (pre.length + 0) 32 ∧
      t = pre.length + C_2.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Register_pk, Reveal_ltk, C_1, S_1, C_2, S_2, C_3] at hm; done)
  simp only [C_2, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_C_2.injEq] at hf
    exact ⟨pre, σ, hs, hstep, by (rw [← hf.2.2.2.2.2.2.2]; try dsimp only [C_1.nc, C_1.sid, C_2.Ckey, C_2.MS, C_2.Skey, C_2.pms, C_3.Ckey, C_3.MS, C_3.Skey, Register_pk.ltkA, S_1.ns, S_2.Ckey, S_2.MS, S_2.Skey]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩

/-- The first linear fact of a commit's step: the server's `St_S_1` of the `ns` in `MS`, or the
    client's `St_C_2` of the `pms` in `MS`. -/
theorem commit_key (hes : ReachableE rules es) {x : Nat} {A B params : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.Commit A B params))) :
    ∃ ri k, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some k ∧
      ((∃ pms nc ks kc p, params = ⟪pub "server", PRF(⟪pms, nc,
          freshValue (p + 0) 32⟫), ks, kc⟫ ∧ k = p + S_1.nFresh + 1 + 0) ∨
       (∃ nc ns ks kc p, params = ⟪pub "client", PRF(⟪freshValue (p + 0) 32,
          nc, ns⟫), ks, kc⟫ ∧ k = p + C_2.nFresh + 1 + 0)) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Register_pk, Reveal_ltk, C_1, S_1, C_2, S_2, C_3] at hact; done)
  · have hln : hs.length = 4 := by have := hstep.checks.1; simpa [S_2] using this
    match hs, hln with
    | [h0, h1, h2, h3], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [S_2]))).2
      simp only [S_2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hf
      obtain ⟨p, -, -, -, hns, rfl⟩ := sts1_origin hes hf
      simp only [S_2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Commit.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact ⟨_, _, hri, by simp [Rule.instAt, mkInstance, S_2, Prem.isLinear], .inl ⟨σ.pms, σ.nc, _, _, p.length, by (try dsimp only [C_1.nc, C_1.sid, C_2.Ckey, C_2.MS, C_2.Skey, C_2.pms, C_3.Ckey, C_3.MS, C_3.Skey, Register_pk.ltkA, S_1.ns, S_2.Ckey, S_2.MS, S_2.Skey]; rw [hns]), rfl⟩⟩
  · have hln : hs.length = 2 := by have := hstep.checks.1; simpa [C_3] using this
    match hs, hln with
    | [h0, h1], _ =>
      have hf := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [C_3]))).2
      simp only [C_3, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hf
      obtain ⟨p, -, -, -, hpms, rfl⟩ := stc2_origin hes hf
      simp only [C_3, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_false, Action.Commit.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact ⟨_, _, hri, by simp [Rule.instAt, mkInstance, C_3, Prem.isLinear], .inr ⟨σ.nc, σ.ns, _, _, p.length, by (try dsimp only [C_1.nc, C_1.sid, C_2.Ckey, C_2.MS, C_2.Skey, C_2.pms, C_3.Ckey, C_3.MS, C_3.Skey, Register_pk.ltkA, S_1.ns, S_2.Ckey, S_2.MS, S_2.Skey]; rw [hpms]), rfl⟩⟩

end

/-- **Two commits on the same parameters are the same event**: they consume the same linear state. -/
theorem commit_unique {tr : ExecTrace} (h : tr.Reachable (theoryTransition rules)) (hlin : Linear Action tr)
    {A B A2 B2 params : Bytes} {i i2 : Nat} (hi : ActionAt tr i (LAction.user (Action.Commit A B params)))
    (hi2 : ActionAt tr i2 (LAction.user (Action.Commit A2 B2 params))) : i = i2 := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, k, hri, hk, hp⟩ := commit_key hes hi
  obtain ⟨ri2, k2, hri2, hk2, hp2⟩ := commit_key hes hi2
  have hkk : k = k2 := by
    rcases hp with ⟨pms, nc, ks, kc, p, rfl, rfl⟩ | ⟨nc, ns, ks, kc, p, rfl, rfl⟩ <;>
      rcases hp2 with ⟨pms', nc', ks', kc', p', he, rfl⟩ | ⟨nc', ns', ks', kc', p', he, rfl⟩
    · have h1 := (tuple_12 (by simp) (by simp) he).2
      rw [eprf, eprf] at h1
      have h2 : ⟪pms, nc, freshValue (p + 0) 32⟫ = ⟪pms', nc', freshValue (p' + 0) 32⟫ := by
        simpa using (node_inj h1).2
      have h3 := tuple_inj sig_known rfl (by simp) h2
      simp only [List.cons.injEq, and_true] at h3
      have := (freshValue_inj₂ h3.2.2).1
      omega
    · exact absurd (tuple_head he) (pub_ne (by decide))
    · exact absurd (tuple_head he) (pub_ne (by decide))
    · have h1 := (tuple_12 (by simp) (by simp) he).2
      rw [eprf, eprf] at h1
      have h2 : ⟪freshValue (p + 0) 32, nc, ns⟫ = ⟪freshValue (p' + 0) 32, nc', ns'⟫ := by
        simpa using (node_inj h1).2
      have := (freshValue_inj₂ (tuple_head h2)).1
      omega
  subst hkk
  exact (hl _ _ 0 0 k ri ri2 hri hri2 hk hk2).1

/-! ## The lemma -/

/-- **`injective_agree`**, proven with Bob DyLean's methodology: a commit comes with its peer's
    `Running` (the encryption predicate of the message it received), unless a long-term key of the
    two was revealed; and two commits on the same parameters are the same event. -/
theorem injective_agree_proof : injective_agree := by
  intro tr h hlin hres actor peer params i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, hev⟩ := act_inv hinv hi
  rcases hev (fun x y hxy => hres.1 x y i ⟨ri, hri, hxy⟩) with ⟨j, hj⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hji, hj⟩ := actionAt_prefix hj
    refine .inl ⟨j, hj, hji, ?_⟩
    rintro ⟨actor2, peer2, i2, hi2, hne⟩
    exact hne (commit_unique h hlin hi hi2)
  · rw [Trace.erase_prefix] at hr
    exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)
  · rw [Trace.erase_prefix] at hr
    exact .inr (.inr ⟨r, (actionAt_prefix hr).2⟩)

end TLS_Handshake
