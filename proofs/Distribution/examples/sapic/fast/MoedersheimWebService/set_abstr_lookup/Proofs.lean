/-
  Design document §14 item 31, §16 (D70, D152): `Knows_Honest_Key_imp_Revoked` of
  `examples/sapic/fast/MoedersheimWebService/set-abstr-lookup.spthy` (Mödersheim's PKI example, with
  the server's database and the clients' keys in the store), on Tamarin's translation of the
  processes, proven with Bob DyLean's methodology, without hypotheses. (The theory is named
  `SetAbst`, as `Distribution/examples/sapic/fast/MoedersheimWebService/set_abstr/Theory.lean`, so Lake builds it separately.)

  The proof is that of `set-abstr.spthy` (`Distribution/examples/sapic/fast/MoedersheimWebService/set_abstr/Proofs.lean`), where the
  client's key is a linear fact `ClientKey(user, ~sk)`. Here the client looks it up,
  `lookup <'USER', user> as ~sk`, which may return any fresh value, unless the restriction `set_in`
  holds: then `~sk` is the value of the last `Insert(<'USER', user>, ~sk)`, an honest key (the
  server's `~sk` or a client's `~nsk`). So the proof runs in the restricted transition system
  (`TamarinDyLean/ProtocolProofs/Restricted.lean`) whose steps keep `set_in`.

  An honest key `sk` has the label `revLab sk`: corrupt once `Revoked(sk)` is logged. The protocol
  publishes an honest key only in `out(~sk)`, after `event Revoked(~sk)`; it publishes public keys,
  and signatures, which do not reveal the key (the signature predicate is `True`). So if the
  attacker knows an honest key, its label is corrupt (`known_corrupt`), and `Revoked(sk)` was logged.
  `pki` and the users are public: the lemma does not need them secret.
-/
import Distribution.examples.sapic.fast.MoedersheimWebService.set_abstr_lookup.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Restricted

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace SetAbst

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels and predicates -/

/-- **The label of an honest key `x`**: corrupt once `Revoked(x)` is logged. -/
def revLab (x : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Revoked x))
  isCorrupt_mono _ _ hle h := let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; trivial
  hashPred_later := by intros; assumption

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An honest key: its label is `revLab` of itself. -/
def honest (sk : Bytes) (tr : ProofTrace) : Prop := sk.Invariant tr ∧ sk.label tr = revLab sk

/-- A client's keys after its lookup of its old key, and its user. -/
def cliOk (nsk sk user : Bytes) (tr : ProofTrace) : Prop := honest nsk tr ∧ honest sk tr ∧ user.Publishable tr

theorem inv_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Invariant tr1) : x.Invariant tr2 :=
  Bytes.Invariant.mono_fast _ _ _ hle h

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem honest_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : honest x tr1) : honest x tr2 :=
  ⟨inv_later hle h.1, by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant x tr1 h.1)]; exact h.2⟩

theorem cliOk_later {a b c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : cliOk a b c tr1) :
    cliOk a b c tr2 :=
  ⟨honest_later hle h.1, honest_later hle h.2.1, pub_later hle h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 pki | .Semistate_111 pki | .State_111 pki | .State_1111 pki | .State_1112 pki
    | .State_11111 pki | .State_111111 pki | .State_111112 pki | .State_1111111 pki _
    | .State_1111121 _ pki _ => pki.Invariant tr
    | .State_11111111 sk _ _ | .State_111111111 _ sk _ _ | .State_1111111111 _ sk _ _
    | .State_11111111111 _ sk _ _ | .State_111111111111 _ sk _ _ | .State_1111111111111 _ sk _ _
    | .State_11111111111111 _ sk _ _ => honest sk tr
    | .State_11111211 nsk pki sk user | .State_111112111 _ nsk pki sk user
    | .State_1111121111 _ nsk pki _ sk user | .State_11111211111 _ nsk pki _ sk user
    | .State_111112111111 _ nsk pki _ sk user | .State_1111121111111 _ nsk pki _ sk user
    | .State_11111211111111 _ nsk pki _ sk user =>
        pki.Invariant tr ∧ (sign(⟪pub "renew", user, pk(nsk)⟫, sk)).Publishable tr
    | .State_11121 _ user | .State_111211 _ user | .Semistate_1112111 _ user | .State_1112111 _ user
    | .State_11121111 _ user => user.Publishable tr
    | .State_111211111 _ nsk user | .State_1112111111 _ nsk _ user => honest nsk tr ∧ user.Publishable tr
    | .State_11121111111 _ nsk _ sk user | .State_111211111111 _ nsk _ sk user
    | .State_1112111111111 _ nsk _ sk user | .State_11121111111111 _ nsk _ sk user
    | .State_111211111111111 _ nsk _ sk user | .State_1112111111111111 _ nsk _ sk user
    | .State_11121111111111111 _ nsk _ sk user | .State_111211111111111111 _ nsk _ sk user =>
        cliOk nsk sk user tr
    | .State_1112111111111111111 _ nsk _ sk user => cliOk nsk sk user tr ∧ (revLab sk).IsCorrupt tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact inv_later hle h
      | exact honest_later hle h
      | exact pub_later hle h
      | exact ⟨inv_later hle h.1, pub_later hle h.2⟩
      | exact ⟨honest_later hle h.1, pub_later hle h.2⟩
      | exact cliOk_later hle h
      | exact ⟨cliOk_later hle h.1, (revLab _).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) h.2⟩

/-- `HonestKey(sk)`: `sk` is an honest key. `Insert(<'USER', user>, sk)`: so is `sk`. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .HonestKey sk => honest sk tr
    | .Insert x v => ∀ u, x = ⟪pub "USER", u⟫ → honest v tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)

/-- The keys `<'SERVER', pki, user>` of the server's database are not `<'USER', u>`. -/
theorem server_ne_user {pki user u : Bytes} : ⟪pub "SERVER", pki, user⟫ ≠ ⟪pub "USER", u⟫ :=
  fun h => pub_ne (by decide) (tuple_head h)

theorem user_inj {a b : Bytes} (h : ⟪pub "USER", a⟫ = ⟪pub "USER", b⟫) : a = b := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

/-! ## The restricted transition system: `set_in` -/

abbrev P : DY.ExecTrace → Prop := SetInDel Action.Insert Action.Delete Action.IsIn

theorem set_in_eq : set_in = P := rfl

/-- **A lookup `IsIn(<'USER', user>, sk)`** (with `set_in`): `sk` is honest, as the last
    `Insert(<'USER', user>, sk)` says. -/
theorem lookup_user {trP : ProofTrace} (hinv : trP.Invariant) (hP : P trP.erase) {t : Nat} {u sk : Bytes}
    (hact : ActionAt trP.erase t (LAction.user (Action.IsIn ⟪pub "USER", u⟫ sk))) : honest sk trP := by
  obtain ⟨t2, ⟨⟨h2, -⟩, -⟩, -⟩ := hP _ _ t hact
  obtain ⟨ri, -, -, hi⟩ := act_inv hinv h2
  exact honest_later (Trace.prefix_le trP t2) (hi u rfl)

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

/-- The label of an honest key, for the rules that generate one. -/
abbrev LH (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun x => revLab x, Usage.nothing)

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

theorem init_ok : RuleInv Init (L0 _) := ⟨by rule_triv Init⟩
theorem p_0__ok : RuleInv p_0_ (L0 _) := ⟨by rule_triv p_0_⟩
theorem p_1__ok : RuleInv p_1_ (L0 _) := ⟨by rule_triv p_1_⟩

theorem newpki_ok : RuleInv newpki_0_1 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newpki_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newpki_0_1]⟩⟩
  rule_concs newpki_0_1
  exact (lift3 hle (hfr 0 (by decide))).1⟩

theorem p_0_11_ok : RuleInv p_0_11 (L0 _) := ⟨by sapic_pass p_0_11⟩
theorem p_1_11_ok : RuleInv p_1_11 (L0 _) := ⟨by sapic_pass p_1_11⟩
theorem p_0_111_ok : RuleInv p_0_111 (L0 _) := ⟨by sapic_pass p_0_111⟩
theorem server_ok : RuleInv Server_0_1111 (L0 _) := ⟨by sapic_pass Server_0_1111⟩
theorem p_0_11111_ok : RuleInv p_0_11111 (L0 _) := ⟨by sapic_pass p_0_11111⟩
theorem innewuser_ok : RuleInv innewuser_0_111111 (L0 _) := ⟨by sapic_pass innewuser_0_111111⟩

theorem newsk_ok : RuleInv newsk_0_1111111 (LH _) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newsk_0_1111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [newsk_0_1111111]⟩⟩
  rule_concs newsk_0_1111111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

theorem lockS_ok : RuleInv lockSERVERuser_0_11111111 (L0 _) := ⟨by sapic_pass lockSERVERuser_0_11111111⟩
theorem honestKeyS1_ok : RuleInv eventHonestKeysk_0_111111111 (L0 _) := ⟨by sapic_act eventHonestKeysk_0_111111111 h⟩
theorem insertS1_ok : RuleInv insertSERVERpkiuserpksk_0_1111111111 (L0 _) :=
  ⟨by sapic_act insertSERVERpkiuserpksk_0_1111111111 (fun u hu => absurd hu server_ne_user)⟩
theorem insertU1_ok : RuleInv insertUSERusersk_0_11111111111 (L0 _) :=
  ⟨by sapic_act insertUSERusersk_0_11111111111 (fun u hu => h)⟩
theorem honestKeyS2_ok : RuleInv eventHonestKeysk_0_111111111111 (L0 _) :=
  ⟨by sapic_act eventHonestKeysk_0_111111111111 h⟩
theorem unlockS_ok : RuleInv unlockSERVERuser_0_1111111111111 (L0 _) := ⟨by sapic_pass unlockSERVERuser_0_1111111111111⟩

theorem outpksk_ok : RuleInv outpksk_0_11111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : honest σ.«sk.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outpksk_0_11111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outpksk_0_11111111111111
    trivial
  · intro m hm
    simp only [outpksk_0_11111111111111, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable (honest_later hle h).1⟩

theorem p_0_111111111111111_ok : RuleInv p_0_111111111111111 (L0 _) := ⟨by rule_triv p_0_111111111111111⟩
theorem inrenew_ok : RuleInv inrenewuserpknsk_0_111112 (L0 _) := ⟨by sapic_pass inrenewuserpknsk_0_111112⟩

theorem insignrenew_ok : RuleInv insignrenewuserpknsksk_0_1111121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : σ.«pki.1».Invariant tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In sign(⟪pub "renew", σ.«user.2», pk(σ.«nsk.1»)⟫, σ.«sk.2»)))
    (by simp [insignrenewuserpknsksk_0_1111121])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, insignrenewuserpknsksk_0_1111121, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [insignrenewuserpknsksk_0_1111121]⟩⟩
  rule_concs insignrenewuserpknsksk_0_1111121
  exact ⟨inv_later hle h1, pub_later hle h2⟩⟩

theorem lockS2_ok : RuleInv lockSERVERuser_0_11111211 (L0 _) := ⟨by sapic_pass lockSERVERuser_0_11111211⟩
theorem lookupS_ok : RuleInv lookupSERVERpkiuseraspksk_0_111112111 (L0 _) :=
  ⟨by sapic_pass lookupSERVERpkiuseraspksk_0_111112111⟩
theorem lookupS1_ok : RuleInv lookupSERVERpkiuseraspksk_1_111112111 (L0 _) :=
  ⟨by rule_triv lookupSERVERpkiuseraspksk_1_111112111⟩
theorem ifpk_ok : RuleInv ifpkskpksk_0_1111121111 (L0 _) := ⟨by sapic_pass ifpkskpksk_0_1111121111⟩
theorem ifpk1_ok : RuleInv ifpkskpksk_1_1111121111 (L0 _) := ⟨by rule_triv ifpkskpksk_1_1111121111⟩
theorem deleteS_ok : RuleInv deleteSERVERpkiuser_0_11111211111 (L0 _) := ⟨by sapic_pass deleteSERVERpkiuser_0_11111211111⟩
theorem insertS2_ok : RuleInv insertSERVERpkiuserpknsk_0_111112111111 (L0 _) :=
  ⟨by sapic_act insertSERVERpkiuserpknsk_0_111112111111 (fun u hu => absurd hu server_ne_user)⟩
theorem unlockS2_ok : RuleInv unlockSERVERuser_0_1111121111111 (L0 _) := ⟨by sapic_pass unlockSERVERuser_0_1111121111111⟩

theorem outconfirm_ok : RuleInv outsignconfirmsignrenewuserpknskskpki_0_11111211111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : σ.«pki.1».Invariant tr ∧ (sign(⟪pub "renew", σ.«user.2», pk(σ.«nsk.1»)⟫, σ.«sk.2»)).Publishable tr :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsignconfirmsignrenewuserpknskskpki_0_11111211111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsignconfirmsignrenewuserpknskskpki_0_11111211111111
    trivial
  · intro m hm
    simp only [outsignconfirmsignrenewuserpknskskpki_0_11111211111111, List.mem_singleton] at hm
    subst hm
    have hs := pub_later hle h.2
    have hpki := inv_later hle h.1
    have hm : ⟪pub "confirm", sign(⟪pub "renew", σ.«user.2», pk(σ.«nsk.1»)⟫, σ.«sk.2»)⟫.Publishable tr' :=
      tuple_publishable sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hs⟩)
    rw [es]
    exact sign_publishable hm.1 hpki (.inl trivial)⟩

theorem p_0_111112111111111_ok : RuleInv p_0_111112111111111 (L0 _) := ⟨by rule_triv p_0_111112111111111⟩
theorem p_0_11111211112_ok : RuleInv p_0_11111211112 (L0 _) := ⟨by rule_triv p_0_11111211112⟩
theorem p_0_1111121112_ok : RuleInv p_0_1111121112 (L0 _) := ⟨by rule_triv p_0_1111121112⟩

theorem newuser_ok : RuleInv newuser_0_1112 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newuser_0_1112, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newuser_0_1112]⟩⟩
  rule_concs newuser_0_1112
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  have hp : fr[0].Publishable tr' := ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩
  exact hp⟩

theorem outuser_ok : RuleInv outuser_0_11121 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : σ.«user.3».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outuser_0_11121, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outuser_0_11121
    exact pub_later hle h
  · intro m hm
    simp only [outuser_0_11121, List.mem_singleton] at hm
    subst hm
    exact pub_later hle h⟩

theorem p_0_111211_ok : RuleInv p_0_111211 (L0 _) := ⟨by sapic_pass p_0_111211⟩
theorem p_1_111211_ok : RuleInv p_1_111211 (L0 _) := ⟨by sapic_pass p_1_111211⟩
theorem client_ok : RuleInv Client_0_1112111 (L0 _) := ⟨by sapic_pass Client_0_1112111⟩

theorem newnsk_ok : RuleInv newnsk_0_11121111 (LH _) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h : σ.«user.3».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newnsk_0_11121111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [newnsk_0_11121111]⟩⟩
  rule_concs newnsk_0_11121111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨⟨hi, hl⟩, pub_later hle h⟩⟩

theorem lockU_ok : RuleInv lockUSERuser_0_111211111 (L0 _) := ⟨by sapic_pass lockUSERuser_0_111211111⟩

/-- **`lookup <'USER', user> as ~sk`** (`set_in`): `sk` is an honest key. -/
theorem lookupU_ok : RuleInvR P lookupUSERuserassk_0_1112111111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : honest σ.«nsk.2» tr ∧ σ.«user.3».Publishable tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupUSERuserassk_0_1112111111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [lookupUSERuserassk_0_1112111111]⟩⟩
  rule_concs lookupUSERuserassk_0_1112111111
  exact ⟨honest_later hle h1.1, lookup_user (u := σ.«user.3») hinv' hP (actionAt_of_loggedAt hlog (by simp [lookupUSERuserassk_0_1112111111])),
    pub_later hle h1.2⟩⟩

theorem lookupU1_ok : RuleInv lookupUSERuserassk_1_1112111111 (L0 _) := ⟨by rule_triv lookupUSERuserassk_1_1112111111⟩
theorem honestKeyC_ok : RuleInv eventHonestKeynsk_0_11121111111 (L0 _) :=
  ⟨by sapic_act eventHonestKeynsk_0_11121111111 h.1⟩
theorem deleteU_ok : RuleInv deleteUSERuser_0_111211111111 (L0 _) := ⟨by sapic_pass deleteUSERuser_0_111211111111⟩
theorem insertU2_ok : RuleInv insertUSERusernsk_0_1112111111111 (L0 _) :=
  ⟨by sapic_act insertUSERusernsk_0_1112111111111 (fun u hu => h.1)⟩
theorem unlockU_ok : RuleInv unlockUSERuser_0_11121111111111 (L0 _) := ⟨by sapic_pass unlockUSERuser_0_11121111111111⟩

theorem outrenew_ok : RuleInv outrenewuserpknsk_0_111211111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : cliOk σ.«nsk.2» σ.«sk.3» σ.«user.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outrenewuserpknsk_0_111211111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outrenewuserpknsk_0_111211111111111
    exact cliOk_later hle h
  · intro m hm
    simp only [outrenewuserpknsk_0_111211111111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hn, -, hu⟩ := cliOk_later hle h
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [ep]
    exact ⟨pub_publishable _ _, hu, pk_publishable hn.1⟩⟩

theorem outsignrenew_ok : RuleInv outsignrenewuserpknsksk_0_1112111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : cliOk σ.«nsk.2» σ.«sk.3» σ.«user.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsignrenewuserpknsksk_0_1112111111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsignrenewuserpknsksk_0_1112111111111111
    exact cliOk_later hle h
  · intro m hm
    simp only [outsignrenewuserpknsksk_0_1112111111111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hn, hk, hu⟩ := cliOk_later hle h
    have hm : ⟪pub "renew", σ.«user.3», pk(σ.«nsk.2»)⟫.Publishable tr' := by
      refine tuple_publishable sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [ep]
      exact ⟨pub_publishable _ _, hu, pk_publishable hn.1⟩
    rw [es]
    exact sign_publishable hm.1 hk.1 (.inl trivial)⟩

theorem insignconfirm_ok : RuleInv insignconfirmsignrenewuserpknskskpki_0_11121111111111111 (L0 _) :=
  ⟨by sapic_pass insignconfirmsignrenewuserpknskskpki_0_11121111111111111⟩

/-- `event Revoked(~sk)`: from now on, `sk`'s label is corrupt. -/
theorem revoked_ok : RuleInv eventRevokedsk_0_111211111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : cliOk σ.«nsk.2» σ.«sk.3» σ.«user.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, eventRevokedsk_0_111211111111111111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [eventRevokedsk_0_111211111111111111]⟩⟩
  rule_concs eventRevokedsk_0_111211111111111111
  exact ⟨cliOk_later hle h, actionAt_of_logged hlog (a := Action.Revoked σ.«sk.3») (List.mem_singleton.2 rfl)⟩⟩

/-- `out(~sk)` after `Revoked(~sk)`: `sk` is publishable, as its label is corrupt. -/
theorem outsk_ok : RuleInv outsk_0_1112111111111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : cliOk σ.«nsk.2» σ.«sk.3» σ.«user.3» tr ∧ (revLab σ.«sk.3»).IsCorrupt tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outsk_0_1112111111111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsk_0_1112111111111111111
    trivial
  · intro m hm
    simp only [outsk_0_1112111111111111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨-, ⟨hki, hkl⟩, -⟩ := cliOk_later hle h.1
    have hc := (revLab σ.«sk.3»).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) h.2
    exact ⟨hki, by rw [hkl]; exact fun trL hleL _ => (revLab σ.«sk.3»).isCorrupt_mono _ _ hleL hc⟩⟩

theorem p_0_11121111111111111111_ok : RuleInv p_0_11121111111111111111 (L0 _) :=
  ⟨by rule_triv p_0_11121111111111111111⟩
theorem p_0_11121111112_ok : RuleInv p_0_11121111112 (L0 _) := ⟨by rule_triv p_0_11121111112⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, init_ok.toR⟩
  · exact ⟨_, p_0__ok.toR⟩
  · exact ⟨_, p_1__ok.toR⟩
  · exact ⟨_, newpki_ok.toR⟩
  · exact ⟨_, p_0_11_ok.toR⟩
  · exact ⟨_, p_1_11_ok.toR⟩
  · exact ⟨_, p_0_111_ok.toR⟩
  · exact ⟨_, server_ok.toR⟩
  · exact ⟨_, p_0_11111_ok.toR⟩
  · exact ⟨_, innewuser_ok.toR⟩
  · exact ⟨_, newsk_ok.toR⟩
  · exact ⟨_, lockS_ok.toR⟩
  · exact ⟨_, honestKeyS1_ok.toR⟩
  · exact ⟨_, insertS1_ok.toR⟩
  · exact ⟨_, insertU1_ok.toR⟩
  · exact ⟨_, honestKeyS2_ok.toR⟩
  · exact ⟨_, unlockS_ok.toR⟩
  · exact ⟨_, outpksk_ok.toR⟩
  · exact ⟨_, p_0_111111111111111_ok.toR⟩
  · exact ⟨_, inrenew_ok.toR⟩
  · exact ⟨_, insignrenew_ok.toR⟩
  · exact ⟨_, lockS2_ok.toR⟩
  · exact ⟨_, lookupS_ok.toR⟩
  · exact ⟨_, lookupS1_ok.toR⟩
  · exact ⟨_, ifpk_ok.toR⟩
  · exact ⟨_, ifpk1_ok.toR⟩
  · exact ⟨_, deleteS_ok.toR⟩
  · exact ⟨_, insertS2_ok.toR⟩
  · exact ⟨_, unlockS2_ok.toR⟩
  · exact ⟨_, outconfirm_ok.toR⟩
  · exact ⟨_, p_0_111112111111111_ok.toR⟩
  · exact ⟨_, p_0_11111211112_ok.toR⟩
  · exact ⟨_, p_0_1111121112_ok.toR⟩
  · exact ⟨_, newuser_ok.toR⟩
  · exact ⟨_, outuser_ok.toR⟩
  · exact ⟨_, p_0_111211_ok.toR⟩
  · exact ⟨_, p_1_111211_ok.toR⟩
  · exact ⟨_, client_ok.toR⟩
  · exact ⟨_, newnsk_ok.toR⟩
  · exact ⟨_, lockU_ok.toR⟩
  · exact ⟨_, lookupU_ok⟩
  · exact ⟨_, lookupU1_ok.toR⟩
  · exact ⟨_, honestKeyC_ok.toR⟩
  · exact ⟨_, deleteU_ok.toR⟩
  · exact ⟨_, insertU2_ok.toR⟩
  · exact ⟨_, unlockU_ok.toR⟩
  · exact ⟨_, outrenew_ok.toR⟩
  · exact ⟨_, outsignrenew_ok.toR⟩
  · exact ⟨_, insignconfirm_ok.toR⟩
  · exact ⟨_, revoked_ok.toR⟩
  · exact ⟨_, outsk_ok.toR⟩
  · exact ⟨_, p_0_11121111111111111111_ok.toR⟩
  · exact ⟨_, p_0_11121111112_ok.toR⟩

/-! ## The lemma -/

/-- **`Knows_Honest_Key_imp_Revoked`**, proven with Bob DyLean's methodology in the transition system
    restricted to `set_in`: an honest key that the attacker knows has a corrupt label, so it was
    revoked. -/
theorem Knows_Honest_Key_imp_Revoked_proof : Knows_Honest_Key_imp_Revoked := by
  intro tr h _ hres sk i d ⟨hi, hd⟩
  obtain ⟨trP, rfl, hinv⟩ :=
    invariant_of_restricted rules P (SetInDel.prefixClosed _ _ _) rules_ok tr h hres.1
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨hski, hskl⟩ : honest sk (trP.prefix i) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hkd, hc⟩ := known_corrupt hinv hd
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkd), ← label_trP (Bytes.wellFormed_of_invariant _ _ hski),
    hskl] at hc
  exact hc

end SetAbst
