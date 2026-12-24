/-
  Design document §16 (D70, D75): `secrecy_session_key` and
  `nonInjectiveAgreementChallenge_Initiator_Acompro` of `examples/idbased/BP_ABSTRACT_IBE_toyExample.spthy`,
  proven with Bob DyLean's methodology, without hypotheses. The theory's equation
  `iddec(idenc(m, IBPub(A, GetIBMasterPublicKey(msk))), IBPriv(A, msk)) = m` gives `idenc` the role
  `ibe` (identity-based encryption, D75): a ciphertext is public, and its invariant asks that the
  plaintext's label flows to the label of the user key `IBPriv(A, msk)` and the encryption predicate,
  or a publishable plaintext.

  As for IBS, `IBPriv` and `GetIBMasterPublicKey` are key derivations: the master public key is
  public, and a user key `IBPriv(A, msk)` is corrupt once `A`'s key or the master key is revealed.
  Alice's challenge `c` is corrupt once Bob's key or the master key is revealed, or once Alice's key
  is revealed after Bob logged `Running('Bob', 'Alice', <'Responder', 'Initiator', c>)` (Bob sends
  `c` back encrypted for Alice). The encryption predicate says what Alice and Bob encrypt: Alice
  `<'Alice', 'Bob', c>` with `c` of that label, Bob `<c, 'response'>` after his `Running` event.
-/
import Distribution.examples.idbased.BP_ABSTRACT_IBE_toyExample.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace BP_ABSTRACT_IBE_toyExample

#tamarin_proof_traces roles [("IBPriv", Tamarin.Role.kdf), ("GetIBMasterPublicKey", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- The master key: corrupt once `Reveal('MASTER_KEY', 'PKG')` is logged. -/
def masterLabel : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Reveal (pub "MASTER_KEY") (pub "PKG")))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- `A`'s key: corrupt once `Reveal('USER_KEY', A)` is logged. -/
def userLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Reveal (pub "USER_KEY") A))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- Bob answered the challenge `c`. -/
def bobRan (c : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Running (pub "Bob") (pub "Alice")
    ⟪pub "Responder", pub "Initiator", c⟫))

theorem bobRan_later {c : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : bobRan c tr1) : bobRan c tr2 :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- Alice's challenge `c`: corrupt once Bob's key or the master key is revealed, or Alice's key after
    Bob answered `c`. -/
def chLabel (c : Bytes) : Label where
  IsCorrupt tr := (userLabel (pub "Bob")).IsCorrupt tr ∨ masterLabel.IsCorrupt tr ∨
    ((userLabel (pub "Alice")).IsCorrupt tr ∧ bobRan c tr)
  isCorrupt_mono _ _ hle := fun h => h.imp ((userLabel _).isCorrupt_mono _ _ hle)
    (Or.imp (masterLabel.isCorrupt_mono _ _ hle)
      (fun ⟨h1, h2⟩ => ⟨(userLabel _).isCorrupt_mono _ _ hle h1, bobRan_later hle h2⟩))

instance preds : AppPreds where
  encPred _ m tr :=
    (∃ c, m = ⟪pub "Alice", pub "Bob", c⟫ ∧ c.WellFormed tr ∧ c.label tr = chLabel c) ∨
    (∃ c, m = ⟪c, pub "response"⟫ ∧ bobRan c tr.erase)
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel h args := if h = "GetIBMasterPublicKey" then Label.pub else
    match args with
    | [a, _] => userLabel a
    | _ => Label.secret

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h
    rcases h with ⟨c, hm, hwf, hl⟩ | ⟨c, hm, hb⟩
    · exact .inl ⟨c, hm, Bytes.WellFormed.mono c tr1 tr2 hle hwf, by rw [← Bytes.label.mono c tr1 tr2 hle hwf]; exact hl⟩
    · exact .inr ⟨c, hm, bobRan_later (Trace.erase.mono tr1 tr2 hle) hb⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- An identity of `A` under the honest master key. -/
def identOk (A mpk usk : Bytes) (tr : ProofTrace) : Prop :=
  ∃ msk, mpk = node "GetIBMasterPublicKey" [msk] ∧ usk = node "IBPriv" [A, msk] ∧ msk.Invariant tr ∧
    msk.label tr = masterLabel

theorem identOk_later {A mpk usk : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : identOk A mpk usk tr1) :
    identOk A mpk usk tr2 := by
  obtain ⟨msk, h1, h2, h3, h4⟩ := h
  exact ⟨msk, h1, h2, Bytes.Invariant.mono_fast _ _ _ hle h3,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h3)]; exact h4⟩

/-- A challenge with its label. -/
def chOk (c : Bytes) (tr : ProofTrace) : Prop := c.Invariant tr ∧ c.label tr = chLabel c

theorem chOk_later {c : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chOk c tr1) : chOk c tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .IB_MasterPrivateKey P msk => P = pub "PKG" ∧ msk.Invariant tr ∧ msk.label tr = masterLabel
    | .IB_Identity _ A mpk usk => identOk A mpk usk tr ∧ A.Publishable tr
    | .St_Alice_0 _ mpk usk ch => identOk (pub "Alice") mpk usk tr ∧ chOk ch tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | IB_MasterPrivateKey P msk =>
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, Bytes.Invariant.mono_fast _ _ _ hle h2,
        by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h2)]; exact h3⟩
    | IB_Identity _ A mpk usk => exact ⟨identOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | St_Alice_0 _ mpk usk ch => exact ⟨identOk_later hle h.1, chOk_later hle h.2⟩

/-- `Secret(c)`: `c` has the challenge's label. `Commit`: if the step's checks hold, Bob answered
    some challenge, or Bob's key or the master key was revealed. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret s => chOk s tr
    | .Commit x y _ => x = pub "Alice" ∧ y = pub "Bob" ∧
        ((∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) →
          (∃ t, bobRan t tr.erase) ∨ (userLabel (pub "Bob")).IsCorrupt tr.erase ∨ masterLabel.IsCorrupt tr.erase)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## The equation and the roles -/

theorem hidenc (xs : List Bytes) : app sig "idenc" xs = node "idenc" xs := app_free sig_known rfl (by decide)
theorem hIBPriv (xs : List Bytes) : app sig "IBPriv" xs = node "IBPriv" xs := app_free sig_known rfl (by decide)
theorem hIBPub (xs : List Bytes) : app sig "IBPub" xs = node "IBPub" xs := app_free sig_known rfl (by decide)
theorem hGMPK (xs : List Bytes) : app sig "GetIBMasterPublicKey" xs = node "GetIBMasterPublicKey" xs :=
  app_free sig_known rfl (by decide)

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "iddec" [.app "idenc" [.var 0, .app "IBPub" [.var 1, .app "GetIBMasterPublicKey" [.var 2]]],
      .app "IBPriv" [.var 1, .var 2]], .var 0⟩] := rfl

/-- `iddec(x, y)` is stuck, or `x` encrypts for the identity of the user key `y`. -/
theorem app_iddec (x y : Bytes) :
    iddec(x, y) = node "iddec" [x, y] ∨
    ∃ m a k, x = node "idenc" [m, node "IBPub" [a, node "GetIBMasterPublicKey" [k]]] ∧ y = node "IBPriv" [a, k] ∧
      iddec(x, y) = m := by
  have hms : (sig.multiset && "iddec" == "union" || sig.dh && Semantics.Signature.dhSyms.contains "iddec") = false := rfl
  obtain ⟨hms1, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app
  simp only [not_union hms1, hdh, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "iddec" [x, y]) with
  | none => exact .inl rfl
  | some b =>
    right
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have := rewrite_root rfl hrw; simp at this
    · have := rewrite_root rfl hrw; simp at this
    · obtain ⟨m, a, k, he, rfl⟩ := rewrite_ibe hrw
      simp only [List.cons.injEq, and_true] at he
      exact ⟨b, a, k, he.1, he.2, rfl⟩

theorem app_snd' (x y : Bytes) : snd(node "pair" [x, y]) = y := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b

theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

/-- `snd` of a value that is not a pair is a stuck destructor, publishable if the value satisfies
    its invariant. -/
theorem snd_stuck_pub {tr : ProofTrace} {d : Bytes} (hd : ∀ x y, d ≠ node "pair" [x, y]) (hi : d.Invariant tr) :
    snd(d).Publishable tr := by
  rcases app_snd sig_known rfl d with ⟨x, y, he, -⟩ | h
  · exact absurd he (hd x y)
  · rw [h]; exact destructor_publishable (by decide) rfl (by simp [hi])

theorem GMPK_role : AppRoles.role "GetIBMasterPublicKey" = some .kdf := rfl
theorem IBPriv_role : AppRoles.role "IBPriv" = some .kdf := rfl
theorem idenc_role : AppRoles.role "idenc" = some (.ibe "IBPub" "GetIBMasterPublicKey" "IBPriv") := rfl

theorem idenc_shape (m p : Bytes) : shape "idenc" [m, p] = .ienc m p "IBPub" "GetIBMasterPublicKey" "IBPriv" := by
  rw [shape_role idenc_role (by decide)]; rfl

/-- An identity-based ciphertext for `A` under the master key `msk` is public; its invariant asks
    that the plaintext's label flows to `A`'s user key and the encryption predicate, or a publishable
    plaintext. -/
theorem idenc_publishable {tr : ProofTrace} {m A msk : Bytes} (hm : m.Invariant tr) (hA : A.Invariant tr)
    (hmsk : msk.Invariant tr) (h : encOk tr m (node "IBPriv" [A, msk]) ∨ m.Publishable tr) :
    (node "idenc" [m, node "IBPub" [A, node "GetIBMasterPublicKey" [msk]]]).Publishable tr := by
  have hg : (node "GetIBMasterPublicKey" [msk]).Invariant tr :=
    (node_Invariant_kdf GMPK_role (by decide) _ tr).2 (by simp [hmsk])
  have hp : (node "IBPub" [A, node "GetIBMasterPublicKey" [msk]]).Invariant tr :=
    node_Invariant_other rfl (by simp [hA, hg])
  have hk : (node "IBPriv" [A, msk]).WellFormed tr := Bytes.wellFormed_of_invariant _ _
    ((node_Invariant_kdf IBPriv_role (by decide) _ tr).2 (by simp [hA, hmsk]))
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hm, hp], ?_⟩, ?_⟩
  · rw [idenc_shape]
    simp only [invExtra, ibeKey?_node]
    exact ⟨hk, h⟩
  · rw [node_label]
    unfold labelRule
    rw [if_neg (by decide), idenc_shape]
    exact Label.canFlow_refl _ _

/-- A received ciphertext for `A` under the master key `msk`. -/
theorem idenc_inv {tr : ProofTrace} {m A msk : Bytes}
    (h : (node "idenc" [m, node "IBPub" [A, node "GetIBMasterPublicKey" [msk]]]).Publishable tr) :
    m.Invariant tr ∧ (encOk tr m (node "IBPriv" [A, msk]) ∨ m.Publishable tr) := by
  have hi := h.1
  rw [node_Invariant, idenc_shape] at hi
  simp only [invExtra, ibeKey?_node] at hi
  exact ⟨hi.1 m (by simp), hi.2.2⟩

theorem kdf_gmpk (xs : List Bytes) : AppPreds.kdfLabel "GetIBMasterPublicKey" xs = Label.pub := if_pos rfl
theorem kdf_ibpriv (a x : Bytes) : AppPreds.kdfLabel "IBPriv" [a, x] = userLabel a := if_neg (by decide)

/-- The master public key is public. -/
theorem gmpk_pub {tr : ProofTrace} {x : Bytes} (hx : x.Invariant tr) :
    (node "GetIBMasterPublicKey" [x]).Publishable tr := by
  refine ⟨(node_Invariant_kdf GMPK_role (by decide) _ tr).2 (by simp [hx]), ?_⟩
  rw [node_label_kdf GMPK_role (by decide), kdf_gmpk]
  intro trL _ hp
  simp only [Label.isCorrupt_join]
  exact .inl hp

/-- A user key `IBPriv(A, msk)` under the honest master key is corrupt only if `A`'s key or the master
    key was revealed. -/
theorem ibpriv_label_corrupt {tr : ProofTrace} {A msk : Bytes} {trL : ExecTrace} (hml : msk.label tr = masterLabel)
    (h : ((node "IBPriv" [A, msk]).label tr).IsCorrupt trL) :
    (userLabel A).IsCorrupt trL ∨ masterLabel.IsCorrupt trL := by
  rcases kdf_corrupt IBPriv_role (by decide) h with h | h
  · rw [kdf_ibpriv] at h; exact .inl h
  · have := h msk (by simp)
    rw [hml] at this
    exact .inr this

/-! ## The rules keep the invariant -/

theorem gen_ok : RuleInvF create_IB_PrivateKeyGenerator (fun _ _ => (fun _ => masterLabel, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, create_IB_PrivateKeyGenerator, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [create_IB_PrivateKeyGenerator, List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, h0.1, h0.2.1⟩
  · intro o ho
    simp only [create_IB_PrivateKeyGenerator, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, by rw [hGMPK]; exact gmpk_pub h0.1⟩⟩

theorem ident_ok : RuleInvF create_IB_identity (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have hm := hprems (Prem.persistent (LFact.user (Fact.IB_MasterPrivateKey (pub "PKG") σ.IBMasterPrivateKey)))
    (by simp [create_IB_identity])
  simp only [Prem.fact, stateInv_user] at hm
  have hm : pub "PKG" = pub "PKG" ∧ σ.IBMasterPrivateKey.Invariant tr ∧ σ.IBMasterPrivateKey.label tr = masterLabel :=
    hm
  obtain ⟨-, hmi, hml⟩ := hm
  refine ⟨by simp [eventInv_mkInstance, create_IB_identity, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [create_IB_identity]⟩⟩
  intro c hc
  simp only [create_IB_identity, List.mem_singleton] at hc
  subst hc
  exact ⟨⟨σ.IBMasterPrivateKey, hGMPK _, hIBPriv _, Bytes.Invariant.mono_fast _ _ _ hle hmi,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hmi)]; exact hml⟩,
    isPub_publishable hwf.2 tr'⟩⟩

theorem revM_ok : RuleInvF Reveal_IB_MasterPrivateKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hm := hprems (Prem.persistent (LFact.user (Fact.IB_MasterPrivateKey σ.PKG σ.IBMasterPrivateKey)))
    (by simp [Reveal_IB_MasterPrivateKey])
  simp only [Prem.fact, stateInv_user] at hm
  have hm : σ.PKG = pub "PKG" ∧ σ.IBMasterPrivateKey.Invariant tr ∧ σ.IBMasterPrivateKey.label tr = masterLabel := hm
  obtain ⟨hP, hmi, hml⟩ := hm
  refine ⟨by simp [eventInv_mkInstance, Reveal_IB_MasterPrivateKey, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [Reveal_IB_MasterPrivateKey], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [Reveal_IB_MasterPrivateKey, List.mem_singleton] at ho
  subst ho
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hmi, ?_⟩
  rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hmi), hml]
  have hr := hj (Action.Reveal (pub "MASTER_KEY") σ.PKG) (by simp [Reveal_IB_MasterPrivateKey])
  rw [hP] at hr
  intro trL hL _
  exact ⟨j, actionAt_later hL hr⟩⟩

theorem revU_ok : RuleInvF Reveal_IB_privkey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hi := hprems (Prem.persistent (LFact.user (Fact.IB_Identity σ.id σ.A σ.Master_pk σ.User_sk)))
    (by simp [Reveal_IB_privkey])
  simp only [Prem.fact, stateInv_user] at hi
  have hi : identOk σ.A σ.Master_pk σ.User_sk tr ∧ σ.A.Publishable tr := hi
  obtain ⟨⟨msk, -, hu, hmi, -⟩, hA⟩ := hi
  refine ⟨by simp [eventInv_mkInstance, Reveal_IB_privkey, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [Reveal_IB_privkey], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [Reveal_IB_privkey, List.mem_singleton] at ho
  subst ho
  rw [hu]
  have hA' := Bytes.Publishable.mono_fast _ _ _ hle hA
  have hmi' := Bytes.Invariant.mono_fast _ _ _ hle hmi
  refine ⟨(node_Invariant_kdf IBPriv_role (by decide) _ tr').2 (by simp [hA'.1, hmi']), ?_⟩
  rw [node_label_kdf IBPriv_role (by decide), kdf_ibpriv]
  have hr := hj (Action.Reveal (pub "USER_KEY") σ.A) (by simp [Reveal_IB_privkey])
  intro trL hL _
  simp only [Label.isCorrupt_join]
  exact .inl ⟨j, actionAt_later hL hr⟩⟩

theorem alice_send_ok : RuleInvF Alice_send (fun _ _ => (fun c => chLabel c, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hi := hprems (Prem.persistent (LFact.user (Fact.IB_Identity σ.id (pub "Alice") σ.Master_pk σ.User_sk)))
    (by simp [Alice_send])
  simp only [Prem.fact, stateInv_user] at hi
  have hi : identOk (pub "Alice") σ.Master_pk σ.User_sk tr ∧ (pub "Alice").Publishable tr := hi
  have hf0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Alice_send, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hf0.1, hf0.2.1⟩
    · trivial
  have hid := identOk_later hle hi.1
  obtain ⟨msk, hmpk, -, hmi, hml⟩ := hid
  have h0 := lift3 hle hf0
  have hch : chOk fr[0] tr' := ⟨h0.1, h0.2.1⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Alice_send, List.mem_singleton] at hc
    subst hc
    exact ⟨identOk_later hle hi.1, hch⟩
  · intro o ho
    simp only [Alice_send, List.mem_singleton] at ho
    subst ho
    have hm : ⟪pub "Alice", pub "Bob", fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, (pub_publishable _ _).1, hch.1⟩)
    (try dsimp only [Alice_send.bobKey, Alice_send.challenge, Alice_send.mOut, Alice_send.plaintext]; rw [hidenc, hIBPub, hmpk])
    refine idenc_publishable hm (pub_publishable _ _).1 hmi (.inl ⟨?_, .inl ⟨fr[0], rfl,
      Bytes.wellFormed_of_invariant _ _ hch.1, hch.2⟩⟩)
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨publishable_canFlow (pub_publishable _ _) _, publishable_canFlow (pub_publishable _ _) _, ?_⟩
    have key : (chLabel fr[0]).CanFlow ((node "IBPriv" [pub "Bob", msk]).label tr') tr'.erase := by
      intro trL _ hc
      rcases ibpriv_label_corrupt hml hc with h | h
      · exact .inl h
      · exact .inr (.inl h)
    rw [← hch.2] at key
    exact key⟩

/-- Bob's answer: the challenge he decrypted is publishable, or Alice's challenge with its label. -/
theorem bob_challenge {tr : ProofTrace} {mIn msk : Bytes} (hin : mIn.Publishable tr) (hmi : msk.Invariant tr) :
    snd(snd(iddec(mIn, node "IBPriv" [pub "Bob", msk]))).Publishable tr ∨
    chOk snd(snd(iddec(mIn, node "IBPriv" [pub "Bob", msk]))) tr := by
  have hk : (node "IBPriv" [pub "Bob", msk]).Invariant tr :=
    (node_Invariant_kdf IBPriv_role (by decide) _ tr).2 (by simp [(pub_publishable "Bob" tr).1, hmi])
  rcases app_iddec mIn (node "IBPriv" [pub "Bob", msk]) with hst | ⟨m, a, k, hx, hy, hpt⟩
  · rw [hst]
    left
    have hd : (node "iddec" [mIn, node "IBPriv" [pub "Bob", msk]]).Invariant tr :=
      node_Invariant_other rfl (by simp [hin.1, hk])
    have h1 := snd_stuck_pub (fun x y he => by have := (node_inj he).1; simp at this) hd
    exact app_publishable sig_known "snd" [_] (by simpa using h1)
  · obtain ⟨rfl, rfl⟩ : a = pub "Bob" ∧ k = msk := by
      have := (node_inj hy).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨this.1.symm, this.2.symm⟩
    rw [hpt]
    subst hx
    obtain ⟨hmI, hok | hpub⟩ := idenc_inv hin
    · rcases hok.2 with ⟨c, rfl, -, hl⟩ | ⟨c, rfl, -⟩
      · right
        rw [tuple_cons sig_known rfl, app_snd', hpair, app_snd']
        exact ⟨tuple_args_Invariant sig_known rfl hmI c (by simp), hl⟩
      · left
        rw [hpair, app_snd']
        exact snd_stuck_pub (fun x y he => pub_ne_node he) (pub_publishable _ _).1
    · left
      have h1 := app_publishable sig_known "snd" [m] (by simpa using hpub)
      exact app_publishable sig_known "snd" [_] (by simpa using h1)

theorem bob_recv_ok : RuleInvF Bob_recv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hi := hprems (Prem.persistent (LFact.user (Fact.IB_Identity σ.id (pub "Bob") σ.Master_pk σ.User_sk)))
    (by simp [Bob_recv])
  have hin := hprems (Prem.linear (LFact.In σ.mIn)) (by simp [Bob_recv])
  simp only [Prem.fact, stateInv_user] at hi
  simp only [Prem.fact, stateInv_In] at hin
  have hi : identOk (pub "Bob") σ.Master_pk σ.User_sk tr ∧ (pub "Bob").Publishable tr := hi
  obtain ⟨⟨msk, hmpk, hu, hmi, hml⟩, -⟩ := hi
  refine ⟨by simp [eventInv_mkInstance, Bob_recv, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Bob_recv], ?_⟩⟩
  obtain ⟨jl, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [Bob_recv, List.mem_singleton] at ho
  subst ho
  have hin' := Bytes.Publishable.mono_fast _ _ _ hle hin
  have hmi' := Bytes.Invariant.mono_fast _ _ _ hle hmi
  have hml' : msk.label tr' = masterLabel := by
    rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hmi)]; exact hml
  (try dsimp only [Bob_recv.aliceKey, Bob_recv.challenge, Bob_recv.mOut, Bob_recv.plaintext, Bob_recv.recipient, Bob_recv.sender]; rw [hidenc, hIBPub, hmpk, hu])
  have hran := hj (Action.Running (pub "Bob") (pub "Alice") ⟪pub "Responder", pub "Initiator",
    snd(snd(iddec(σ.mIn, σ.User_sk)))⟫) (by simp [Bob_recv])
  rw [hu] at hran
  rcases bob_challenge hin' hmi' with hp | hc
  · have hm : ⟪snd(snd(iddec(σ.mIn, node "IBPriv" [pub "Bob", msk]))),
        pub "response"⟫.Publishable tr' := by
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hp, pub_publishable _ _⟩
    exact idenc_publishable hm.1 (pub_publishable _ _).1 hmi' (.inr hm)
  · have hm : ⟪snd(snd(iddec(σ.mIn, node "IBPriv" [pub "Bob", msk]))),
        pub "response"⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hc.1, (pub_publishable _ _).1⟩)
    refine idenc_publishable hm (pub_publishable _ _).1 hmi' (.inl ⟨?_, .inr ⟨_, rfl, jl, hran⟩⟩)
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, publishable_canFlow (pub_publishable _ _) _⟩
    rw [hc.2]
    intro trL hL hcor
    rcases ibpriv_label_corrupt hml' hcor with h | h
    · exact .inr (.inr ⟨h, jl, actionAt_later hL hran⟩)
    · exact .inr (.inl h)⟩

theorem alice_recv_ok : RuleInvF Alice_recv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hi := hprems (Prem.linear (LFact.user (Fact.St_Alice_0 σ.id σ.Master_pk σ.User_sk σ.challenge)))
    (by simp [Alice_recv])
  have hin := hprems (Prem.linear (LFact.In σ.mIn)) (by simp [Alice_recv])
  simp only [Prem.fact, stateInv_user] at hi
  simp only [Prem.fact, stateInv_In] at hin
  have hi : identOk (pub "Alice") σ.Master_pk σ.User_sk tr ∧ chOk σ.challenge tr := hi
  obtain ⟨⟨msk, hmpk, hu, hmi, hml⟩, hch⟩ := hi
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [Alice_recv], by simp [Alice_recv]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Alice_recv, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  all_goals try trivial
  refine ⟨rfl, rfl, fun heq => ?_⟩
  have e := heq iddec(σ.mIn, σ.User_sk) ⟪σ.challenge, pub "response"⟫ (by simp [Alice_recv])
  rw [hu] at e
  have hcor : (chLabel σ.challenge).IsCorrupt tr.erase →
      (∃ t, bobRan t tr.erase) ∨ (userLabel (pub "Bob")).IsCorrupt tr.erase ∨ masterLabel.IsCorrupt tr.erase := by
    rintro (h | h | ⟨-, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl ⟨_, h⟩
  rcases app_iddec σ.mIn (node "IBPriv" [pub "Alice", msk]) with hst | ⟨m, a, k, hx, hy, hpt⟩
  · rw [hst, hpair] at e
    have := (node_inj e).1
    simp at this
  · obtain ⟨rfl, rfl⟩ : a = pub "Alice" ∧ k = msk := by
      have := (node_inj hy).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨this.1.symm, this.2.symm⟩
    rw [hpt] at e
    subst e
    rw [hx] at hin
    obtain ⟨-, hok | hpub⟩ := idenc_inv hin
    · rcases hok.2 with ⟨c, hc, -⟩ | ⟨c, hc, hb⟩
      · rw [hpair, tuple_cons sig_known rfl, hpair] at hc
        have := (node_inj hc).2
        simp only [List.cons.injEq, and_true] at this
        exact absurd this.2 (fun h => pub_ne_node h)
      · rw [hpair, hpair] at hc
        have := (node_inj hc).2
        simp only [List.cons.injEq, and_true] at this
        exact .inl ⟨c, hb⟩
    · have hcp := tuple_args_publishable sig_known rfl hpub (by simp) σ.challenge (by simp)
      have := corrupt_of_canFlow hcp.2
      rw [hch.2] at this
      exact hcor this⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, gen_ok⟩
  · exact ⟨_, ident_ok⟩
  · exact ⟨_, revM_ok⟩
  · exact ⟨_, revU_ok⟩
  · exact ⟨_, alice_send_ok⟩
  · exact ⟨_, bob_recv_ok⟩
  · exact ⟨_, alice_recv_ok⟩

/-! ## The lemmas -/

/-- **`secrecy_session_key`**: Alice's challenge is corrupt only if Bob's key, the master key or
    Alice's key was revealed. -/
theorem secrecy_session_key_proof : secrecy_session_key := by
  intro tr h _ hres s i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, ⟨hsi, hsl⟩⟩ := act_inv hinv hi
  by_cases hk : ∃ j, ActionAt trP.erase j (LAction.K s : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hk
    obtain ⟨hsj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsj),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hsi), hsl] at hcj
    rcases hcj with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨⟨l, hl⟩, -⟩
    · exact .inr (.inl ⟨l, hl⟩)
    · exact .inr (.inr ⟨l, hl⟩)
    · exact .inl ⟨l, hl⟩
  · exact .inl hk

/-- **`nonInjectiveAgreementChallenge_Initiator_Acompro`**: Alice's commitment decrypted her challenge,
    so Bob answered some challenge, or his key or the master key was revealed. -/
theorem nonInjectiveAgreementChallenge_Initiator_Acompro_proof : nonInjectiveAgreementChallenge_Initiator_Acompro := by
  intro tr h _ hres a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, ⟨rfl, rfl, hC⟩⟩ := act_inv hinv hi
  rcases hC (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩) with ⟨c, j, hj⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [Trace.erase_prefix] at hj; exact .inl ⟨c, j, (actionAt_prefix hj).2⟩
  · rw [Trace.erase_prefix] at hr; exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)
  · rw [Trace.erase_prefix] at hr; exact .inr (.inr ⟨r, (actionAt_prefix hr).2⟩)

end BP_ABSTRACT_IBE_toyExample
