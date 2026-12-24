/-
  Design document §16 (D70): `nonInjectiveAgreementChallenge_Initiator_Acompro` and
  `nonInjectiveAgreementChallenge_Responder_Bcompro` of `examples/idbased/BP_ABSTRACT_IBS_toyExample.spthy`,
  proven with Bob DyLean's methodology, without hypotheses. The theory's equation
  `idverify(idsign(m, IBPriv(A, msk)), m, IBPub(A, GetIBMasterPublicKey(msk))) = true` is a user test
  (`RRule.isTest`).

  The proof declares `idsign(m, k)` a MAC with its key last (public; its invariant asks the MAC
  predicate of `k`, or a publishable `k`), and `IBPriv` and `GetIBMasterPublicKey` key derivations:
  the master public key is public, and a user key `IBPriv(A, msk)` is corrupt once `A`'s key or the
  master key `msk` is revealed. The MAC predicate says what Alice and Bob sign: Alice
  `<'Alice', 'Bob', c>` after `Running('Alice', 'Bob', <'Initiator', 'Responder', c>)`, Bob a challenge
  `c` after `Running('Bob', 'Alice', <'Responder', 'Initiator', c>)`. A check `idverify(s, m, IBPub(A,
  mpk)) = true` makes `s = idsign(m, IBPriv(A, msk))` for the honest master key, so the signer ran,
  or a key was revealed.
-/
import Distribution.examples.idbased.BP_ABSTRACT_IBS_toyExample.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace BP_ABSTRACT_IBS_toyExample

#tamarin_proof_traces roles [("idsign", Tamarin.Role.macR), ("IBPriv", Tamarin.Role.kdf),
  ("GetIBMasterPublicKey", Tamarin.Role.kdf)]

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

/-- What Alice and Bob sign. -/
def signedBy (k m : Bytes) (tr : ExecTrace) : Prop :=
  (∀ x, k = node "IBPriv" [pub "Alice", x] → ∃ c, m = ⟪pub "Alice", pub "Bob", c⟫ ∧
    ∃ j, ActionAt tr j (LAction.user (Action.Running (pub "Alice") (pub "Bob")
      ⟪pub "Initiator", pub "Responder", c⟫))) ∧
  (∀ x, k = node "IBPriv" [pub "Bob", x] → ∃ j, ActionAt tr j (LAction.user (Action.Running (pub "Bob")
      (pub "Alice") ⟪pub "Responder", pub "Initiator", m⟫)))

theorem signedBy_later {k m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : signedBy k m tr1) :
    signedBy k m tr2 :=
  ⟨fun x hx => let ⟨c, hm, j, hj⟩ := h.1 x hx; ⟨c, hm, j, actionAt_later hle hj⟩,
   fun x hx => let ⟨j, hj⟩ := h.2 x hx; ⟨j, actionAt_later hle hj⟩⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  macPred k m tr := signedBy k m tr.erase
  kdfLabel h args := if h = "GetIBMasterPublicKey" then Label.pub else
    match args with
    | [a, _] => userLabel a
    | _ => Label.secret

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle h
    exact signedBy_later (Trace.erase.mono tr1 tr2 hle) h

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

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .IB_MasterPrivateKey P msk => P = pub "PKG" ∧ msk.Invariant tr ∧ msk.label tr = masterLabel
    | .IB_Identity _ A mpk usk => identOk A mpk usk tr ∧ A.Publishable tr
    | .St_Alice_0 _ mpk usk ch => identOk (pub "Alice") mpk usk tr ∧ ch.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | IB_MasterPrivateKey P msk =>
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, Bytes.Invariant.mono_fast _ _ _ hle h2,
        by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h2)]; exact h3⟩
    | IB_Identity _ A mpk usk => exact ⟨identOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | St_Alice_0 _ mpk usk ch => exact ⟨identOk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩

/-- `Commit`: Bob's commitment names Alice's run, Alice's names Bob's run, unless a key was revealed. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Commit x y t => (∀ a b, LAction.user (Action.Eq a b) ∈ acts → a = b) →
        (x = pub "Bob" ∧ y = pub "Alice" ∧ ∃ ch, t = ⟪pub "Responder", pub "Initiator", ch⟫ ∧
          ((∃ c j, ActionAt tr.erase j (LAction.user (Action.Running (pub "Alice") (pub "Bob")
              ⟪pub "Initiator", pub "Responder", c⟫))) ∨
            (userLabel (pub "Alice")).IsCorrupt tr.erase ∨ masterLabel.IsCorrupt tr.erase)) ∨
        (x = pub "Alice" ∧ y = pub "Bob" ∧ ∃ ch, t = ⟪pub "Initiator", pub "Responder", ch⟫ ∧
          ((∃ c j, ActionAt tr.erase j (LAction.user (Action.Running (pub "Bob") (pub "Alice")
              ⟪pub "Responder", pub "Initiator", c⟫))) ∨
            (userLabel (pub "Bob")).IsCorrupt tr.erase ∨ masterLabel.IsCorrupt tr.erase))
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## The equation and the roles -/

theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)
theorem hidsign (xs : List Bytes) : app sig "idsign" xs = node "idsign" xs := app_free sig_known rfl (by decide)
theorem hIBPriv (xs : List Bytes) : app sig "IBPriv" xs = node "IBPriv" xs := app_free sig_known rfl (by decide)
theorem hIBPub (xs : List Bytes) : app sig "IBPub" xs = node "IBPub" xs := app_free sig_known rfl (by decide)
theorem hGMPK (xs : List Bytes) : app sig "GetIBMasterPublicKey" xs = node "GetIBMasterPublicKey" xs :=
  app_free sig_known rfl (by decide)

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "idverify" [.app "idsign" [.var 0, .app "IBPriv" [.var 1, .var 2]], .var 0,
      .app "IBPub" [.var 1, .app "GetIBMasterPublicKey" [.var 2]]], .app "true" []⟩] := rfl

theorem rewrite_idverify {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "idverify" [.app "idsign" [.var 0, .app "IBPriv" [.var 1, .var 2]], .var 0,
      .app "IBPub" [.var 1, .app "GetIBMasterPublicKey" [.var 2]]], .app "true" []⟩ f args = some b) :
    ∃ m A x, args = [node "idsign" [m, node "IBPriv" [A, x]], m, node "IBPub" [A, node "GetIBMasterPublicKey" [x]]] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [a1, a2, a3], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      have hlx := matchEquationTerms_length hxs
      match xs, hlx, hxs with
      | [m, k], _, hxs =>
        obtain ⟨t1, ht1, ht2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, ht3, ht4⟩ := matchEquationTerms_cons ht2
        obtain rfl := matchEquationTerms_nil ht4
        rcases matchEquationTerm_var ht1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl1
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app ht3
        have hly := matchEquationTerms_length hys
        match ys, hly, hys with
        | [A, x], _, hys =>
          obtain ⟨u1, hu1, hu2⟩ := matchEquationTerms_cons hys
          obtain ⟨u2, hu3, hu4⟩ := matchEquationTerms_cons hu2
          obtain rfl := matchEquationTerms_nil hu4
          rcases matchEquationTerm_var hu1 with ⟨hl2, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl2
          rcases matchEquationTerm_var hu3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
          · simp [List.lookup] at hl3
          rcases matchEquationTerm_var h3 with ⟨hl4, rfl⟩ | ⟨hl4, -⟩
          rotate_left
          · simp [List.lookup] at hl4
          simp [List.lookup] at hl4
          subst hl4
          obtain ⟨zs, rfl, hzs⟩ := matchEquationTerm_app h5
          have hlz := matchEquationTerms_length hzs
          match zs, hlz, hzs with
          | [A', q], _, hzs =>
            obtain ⟨v1, hv1, hv2⟩ := matchEquationTerms_cons hzs
            obtain ⟨v2, hv3, hv4⟩ := matchEquationTerms_cons hv2
            obtain rfl := matchEquationTerms_nil hv4
            rcases matchEquationTerm_var hv1 with ⟨hl5, rfl⟩ | ⟨hl5, -⟩
            rotate_left
            · simp [List.lookup] at hl5
            simp [List.lookup] at hl5
            subst hl5
            obtain ⟨ws, rfl, hws⟩ := matchEquationTerm_app hv3
            have hlw := matchEquationTerms_length hws
            match ws, hlw, hws with
            | [x'], _, hws =>
              obtain ⟨w1, hw1, -⟩ := matchEquationTerms_cons hws
              rcases matchEquationTerm_var hw1 with ⟨hl6, -⟩ | ⟨hl6, -⟩
              · simp [List.lookup] at hl6
                subst hl6
                exact ⟨m, A, x, rfl⟩
              · simp [List.lookup] at hl6
  · simp at h

/-- A check `idverify(s, m, p) = true`: `s` signs `m` with a user key whose public key is `p`. -/
theorem app_idverify_true {s m p : Bytes} (h : idverify(s, m, p) = node "true" []) :
    ∃ A x, s = node "idsign" [m, node "IBPriv" [A, x]] ∧ p = node "IBPub" [A, node "GetIBMasterPublicKey" [x]] := by
  have hms : (sig.multiset && "idverify" == "union" || sig.dh && Semantics.Signature.dhSyms.contains "idverify") = false :=
    rfl
  obtain ⟨hms1, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app at h
  simp only [not_union hms1, hdh, Bool.false_eq_true, ↓reduceIte] at h
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "idverify" [s, m, p]) with
  | none => rw [hfs] at h; exact absurd (node_inj h).1 (by decide)
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have := rewrite_root rfl hrw; simp at this
    · have := rewrite_root rfl hrw; simp at this
    · obtain ⟨m', A, x, he⟩ := rewrite_idverify hrw
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨h1, rfl, h3⟩ := he
      exact ⟨A, x, h1, h3⟩

theorem idsign_role : AppRoles.role "idsign" = some .macR := rfl
theorem IBPriv_role : AppRoles.role "IBPriv" = some .kdf := rfl
theorem GMPK_role : AppRoles.role "GetIBMasterPublicKey" = some .kdf := rfl

/-- A signature `idsign(m, k)` is public; its invariant asks the MAC predicate of `k`, or a
    publishable `k`. -/
theorem idsign_publishable {tr : ProofTrace} {m k : Bytes} (hk : k.Invariant tr) (hm : m.Invariant tr)
    (hp : AppPreds.macPred k m tr ∨ k.Publishable tr) : (node "idsign" [m, k]).Publishable tr := by
  have hcr : "idsign" ∉ reserved := by decide
  have hd : ¬ ("idsign" ∈ destructors ∨ "idsign" = "pk") := by decide
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm], by rw [shape_role idsign_role hcr]; exact hp⟩, ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg hd, shape_role idsign_role hcr]
  exact Label.canFlow_refl _ _

/-- A received signature: the MAC predicate of its key, or a publishable key. -/
theorem idsign_inv {tr : ProofTrace} {m k : Bytes} (h : (node "idsign" [m, k]).Publishable tr) :
    AppPreds.macPred k m tr ∨ k.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_role idsign_role (by decide)] at hi
  exact hi.2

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

/-- A publishable user key `IBPriv(A, msk)` under the honest master key: `A`'s key or the master key
    was revealed. -/
theorem ibpriv_corrupt {tr : ProofTrace} {A msk : Bytes} (hml : msk.label tr = masterLabel)
    (hkp : (node "IBPriv" [A, msk]).Publishable tr) :
    (userLabel A).IsCorrupt tr.erase ∨ masterLabel.IsCorrupt tr.erase := by
  rcases kdf_corrupt IBPriv_role (by decide) (corrupt_of_canFlow hkp.2) with h | h
  · rw [kdf_ibpriv] at h; exact .inl h
  · have := h msk (by simp)
    rw [hml] at this
    exact .inr this

theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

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

theorem alice_send_ok : RuleInvF Alice_send (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hi := hprems (Prem.persistent (LFact.user (Fact.IB_Identity σ.id (pub "Alice") σ.Master_pk σ.User_sk)))
    (by simp [Alice_send])
  simp only [Prem.fact, stateInv_user] at hi
  have hi : identOk (pub "Alice") σ.Master_pk σ.User_sk tr ∧ (pub "Alice").Publishable tr := hi
  refine ⟨by simp [eventInv_mkInstance, Alice_send, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have hj : ∀ a ∈ Alice_send.actions σ fr, ActionAt tr'.erase tr.length (LAction.user a) :=
    fun a ha => actionAt_of_loggedAt hlog ha
  have hid := identOk_later hle hi.1
  obtain ⟨msk, -, hu, hmi, -⟩ := hid
  have h0 := lift3 hle (hfr 0 (by decide))
  have hch : fr[0].Publishable tr' := pub_label h0.1 h0.2.1
  have hm : ⟪pub "Alice", pub "Bob", fr[0]⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_publishable _ _, hch⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Alice_send, List.mem_singleton] at hc
    subst hc
    exact ⟨identOk_later hle hi.1, hch⟩
  · intro o ho
    simp only [Alice_send, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, hm⟩
    rw [hidsign, hu]
    refine idsign_publishable ((node_Invariant_kdf IBPriv_role (by decide) _ tr').2
      (by simp [(pub_publishable "Alice" tr').1, hmi])) hm.1 (.inl ⟨fun x _ => ?_, fun x hx => ?_⟩)
    · exact ⟨fr[0], rfl, tr.length, hj _ (by simp [Alice_send] <;> rfl)⟩
    · exact absurd (pub_eq_pub.1 (List.cons.inj (node_inj hx).2).1) (by decide)⟩

theorem bob_recv_ok : RuleInvF Bob_recv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hi := hprems (Prem.persistent (LFact.user (Fact.IB_Identity σ.id (pub "Bob") σ.Master_pk σ.User_sk)))
    (by simp [Bob_recv])
  have hin := hprems (Prem.linear (LFact.In ⟪σ.s, ⟪pub "Alice", pub "Bob", σ.challenge⟫⟫))
    (by simp [Bob_recv])
  simp only [Prem.fact, stateInv_user] at hi
  simp only [Prem.fact, stateInv_In] at hin
  have hi : identOk (pub "Bob") σ.Master_pk σ.User_sk tr ∧ (pub "Bob").Publishable tr := hi
  obtain ⟨⟨msk, hmpk, hu, hmi, hml⟩, -⟩ := hi
  have hs := tuple_args_publishable sig_known rfl hin (by simp) σ.s (by simp)
  have hm := tuple_args_publishable sig_known rfl hin (by simp) ⟪pub "Alice", pub "Bob", σ.challenge⟫
    (by simp)
  have hch := tuple_args_publishable sig_known rfl hm (by simp) σ.challenge (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [Bob_recv], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Bob_recv, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals try trivial
    intro heq
    have e := heq true() idverify(σ.s, ⟪pub "Alice", pub "Bob", σ.challenge⟫,
      IBPub(pub "Alice", σ.Master_pk)) (by simp [Bob_recv])
    rw [htrue] at e
    obtain ⟨A, x, hsig, hpub⟩ := app_idverify_true e.symm
    rw [hIBPub, hmpk] at hpub
    have hp := (node_inj hpub).2
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨rfl, hx⟩ := hp
    obtain rfl := List.head_eq_of_cons_eq (node_inj hx).2
    rw [hsig] at hs
    refine .inl ⟨rfl, rfl, σ.challenge, rfl, ?_⟩
    rcases idsign_inv hs with hmac | hkp
    · obtain ⟨c, -, j, hj⟩ := hmac.1 msk rfl
      exact .inl ⟨c, j, hj⟩
    · exact .inr (ibpriv_corrupt hml hkp)
  · obtain ⟨jl, hj⟩ := actionsAt_of_logged hlog
    intro o ho
    simp only [Bob_recv, List.mem_singleton] at ho
    subst ho
    have hch' := Bytes.Publishable.mono_fast _ _ _ hle hch
    have hmi' := Bytes.Invariant.mono_fast _ _ _ hle hmi
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, hch'⟩
    rw [hidsign, hu]
    refine idsign_publishable ((node_Invariant_kdf IBPriv_role (by decide) _ tr').2
      (by simp [(pub_publishable "Bob" tr').1, hmi'])) hch'.1 (.inl ⟨fun x hx => ?_, fun x _ => ?_⟩)
    · exact absurd (pub_eq_pub.1 (List.cons.inj (node_inj hx).2).1) (by decide)
    · exact ⟨jl, hj _ (by simp [Bob_recv])⟩⟩

theorem alice_recv_ok : RuleInvF Alice_recv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hi := hprems (Prem.linear (LFact.user (Fact.St_Alice_0 σ.id σ.Master_pk σ.User_sk σ.challenge)))
    (by simp [Alice_recv])
  have hin := hprems (Prem.linear (LFact.In ⟪σ.s, σ.challenge⟫)) (by simp [Alice_recv])
  simp only [Prem.fact, stateInv_user] at hi
  simp only [Prem.fact, stateInv_In] at hin
  have hi : identOk (pub "Alice") σ.Master_pk σ.User_sk tr ∧ σ.challenge.Publishable tr := hi
  obtain ⟨⟨msk, hmpk, -, hmi, hml⟩, -⟩ := hi
  have hs := tuple_args_publishable sig_known rfl hin (by simp) σ.s (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [Alice_recv], by simp [Alice_recv]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Alice_recv, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  all_goals try trivial
  intro heq
  have e := heq true() idverify(σ.s, σ.challenge, IBPub(pub "Bob", σ.Master_pk))
    (by simp [Alice_recv])
  rw [htrue] at e
  obtain ⟨A, x, hsig, hpub⟩ := app_idverify_true e.symm
  rw [hIBPub, hmpk] at hpub
  have hp := (node_inj hpub).2
  simp only [List.cons.injEq, and_true] at hp
  obtain ⟨rfl, hx⟩ := hp
  obtain rfl := List.head_eq_of_cons_eq (node_inj hx).2
  rw [hsig] at hs
  refine .inr ⟨rfl, rfl, σ.challenge, rfl, ?_⟩
  rcases idsign_inv hs with hmac | hkp
  · obtain ⟨j, hj⟩ := hmac.2 msk rfl
    exact .inl ⟨σ.challenge, j, hj⟩
  · exact .inr (ibpriv_corrupt hml hkp)⟩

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

/-- **`nonInjectiveAgreementChallenge_Responder_Bcompro`**: Bob's commitment checked Alice's
    signature, so Alice ran, or her key or the master key was revealed. -/
theorem nonInjectiveAgreementChallenge_Responder_Bcompro_proof : nonInjectiveAgreementChallenge_Responder_Bcompro := by
  intro tr h _ hres a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hC⟩ := act_inv hinv hi
  rcases hC (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩) with ⟨rfl, rfl, ch, -, hcase⟩ | ⟨-, -, ch, ht, -⟩
  · rcases hcase with ⟨c, j, hj⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Trace.erase_prefix] at hj; exact .inl ⟨c, j, (actionAt_prefix hj).2⟩
    · rw [Trace.erase_prefix] at hr; exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)
    · rw [Trace.erase_prefix] at hr; exact .inr (.inr ⟨r, (actionAt_prefix hr).2⟩)
  · exact absurd (tuple_head ht) (pub_ne (by decide))

/-- **`nonInjectiveAgreementChallenge_Initiator_Acompro`**: Alice's commitment checked Bob's
    signature on her challenge, so Bob ran, or his key or the master key was revealed. -/
theorem nonInjectiveAgreementChallenge_Initiator_Acompro_proof : nonInjectiveAgreementChallenge_Initiator_Acompro := by
  intro tr h _ hres a b t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hC⟩ := act_inv hinv hi
  rcases hC (fun x y hm => hres.1 x y i ⟨ri, hri, hm⟩) with ⟨-, -, ch, ht, -⟩ | ⟨rfl, rfl, ch, -, hcase⟩
  · exact absurd (tuple_head ht) (pub_ne (by decide))
  · rcases hcase with ⟨c, j, hj⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Trace.erase_prefix] at hj; exact .inl ⟨c, j, (actionAt_prefix hj).2⟩
    · rw [Trace.erase_prefix] at hr; exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)
    · rw [Trace.erase_prefix] at hr; exact .inr (.inr ⟨r, (actionAt_prefix hr).2⟩)

end BP_ABSTRACT_IBS_toyExample
