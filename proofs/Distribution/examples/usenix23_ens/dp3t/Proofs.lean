/-
  Design document §16 (D70, D72): `upload_auth` of `examples/usenix23-ens/dp3t.spthy`, proven with
  Bob DyLean's methodology, without hypotheses. D72 renamed the theory's `sign` and `verify` to
  `sign_u` and `verify_u`; the proof gives `sign_u` the role `mac` (a signature `sign_u(sk(x), m)` is
  public, and honest only under the MAC predicate of `sk(x)` or a known `x`) and `prf` the role
  `kdf` with a public label (the broadcast `prg(prf(k, 'DP3T_HYBRID'), $ctr)` is public).

  The labels: a phone's key `k` is corrupt once `CorruptPhoneKey` reveals it, once the phone tested
  positive, or once a corrupt phone helped another phone's positive test (the second case of
  `MaliciousUpload`); a test's `r` once `CorruptPhoneTestDBRead` reveals it; a health authority's or
  a backend's key once its state is corrupted. A hash `h(<k, d, r, 'test'>)` is also corrupt once the
  phone that created `k` tested positive. The MAC predicate says that a health authority's key signs
  `<cc, d, H, 'postest'>` only after a positive test of a phone that created a key `k` with
  `H = h(<k, d, r, 'test'>)`, or of a phone that a corrupt phone spoke for before.

  The channel `!Chan` records the origin of its messages; phone identifiers are fresh, so the
  adversary's reading rules (`$party` public) never read a phone's upload. A backend that releases
  `k` checked a health authority's signature on `h(<k, dayKey, r, 'test'>)`: an honest signature
  gives a positive test of `k`'s phone or `MaliciousUpload`'s second case; a forged one needs the
  authority's key, and, for an honest phone's upload after a forged notification, the hash, which
  needs `k` and `r` revealed; for an adversary's upload, `k`. A key's creator is unique: its value
  is the fresh value of the position before its `CreateKey` (D62).
-/
import Distribution.examples.usenix23_ens.dp3t.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace DP3T

#tamarin_proof_traces roles [("sign_u", Tamarin.Role.mac), ("prf", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- The action `a` is logged. -/
def logged (tr : ExecTrace) (a : Action) : Prop := ∃ j, ActionAt tr j (LAction.user a)

theorem logged_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {a : Action} (h : logged tr1 a) : logged tr2 a :=
  let ⟨j, hj⟩ := h; ⟨j, actionAt_later hle hj⟩

/-- `MaliciousUpload`'s second case: a corrupt phone `idV ≠ id` spoke before `idV`'s positive test. -/
def mu2 (id : Bytes) (tr : ExecTrace) : Prop :=
  ∃ idV dt t5 p t6, ActionAt tr t5 (LAction.user (Action.TestPositive idV dt)) ∧
    ActionAt tr t6 (LAction.user (Action.Corrupt ⟪pub "P", idV⟫ (pub "CorruptPhoneSend") p)) ∧ t6 < t5 ∧ ¬ idV = id

theorem mu2_later {id : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : mu2 id tr1) : mu2 id tr2 :=
  let ⟨idV, dt, t5, p, t6, h1, h2, h3, h4⟩ := h
  ⟨idV, dt, t5, p, t6, actionAt_later hle h1, actionAt_later hle h2, h3, h4⟩

/-- The key `k` of the phone `id`: corrupt once revealed, once the phone tested positive, in
    `MaliciousUpload`'s second case, or once a backend released it. -/
def keyL (id k : Bytes) : Label where
  IsCorrupt tr := logged tr (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneKey") k) ∨
    (∃ dt, logged tr (Action.TestPositive id dt)) ∨ mu2 id tr ∨ ∃ c, logged tr (Action.BackendReleaseKey c k)
  isCorrupt_mono _ _ hle h := by
    rcases h with h | ⟨dt, h⟩ | h | ⟨c, h⟩
    · exact .inl (logged_later hle h)
    · exact .inr (.inl ⟨dt, logged_later hle h⟩)
    · exact .inr (.inr (.inl (mu2_later hle h)))
    · exact .inr (.inr (.inr ⟨c, logged_later hle h⟩))

/-- The value `r` of the phone `id`'s test of the day `d`. -/
def rL (id d r : Bytes) : Label where
  IsCorrupt tr := logged tr (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneTestDBRead") ⟪r, d⟫)
  isCorrupt_mono _ _ hle h := logged_later hle h

/-- The key `x` of the health authority of `CC`. -/
def haL (CC x : Bytes) : Label where
  IsCorrupt tr := logged tr (Action.Corrupt ⟪pub "HA", CC⟫ (pub "CorruptHAState") sk(x))
  isCorrupt_mono _ _ hle h := logged_later hle h

/-- The key `x` of the backend of `CC`. -/
def bL (CC x : Bytes) : Label where
  IsCorrupt tr := logged tr (Action.Corrupt ⟪pub "B", CC⟫ (pub "CorruptBState") sk(x))
  isCorrupt_mono _ _ hle h := logged_later hle h

/-- A test hash `h(<k, d, r, 'test'>)` of a key whose phone tested positive. -/
def hashL (x : Bytes) : Label where
  IsCorrupt tr := ∃ k d r id dt, x = ⟪k, d, r, pub "test"⟫ ∧ logged tr (Action.CreateKey id d k) ∧
    logged tr (Action.TestPositive id dt)
  isCorrupt_mono _ _ hle h :=
    let ⟨k, d, r, id, dt, hx, h1, h2⟩ := h
    ⟨k, d, r, id, dt, hx, logged_later hle h1, logged_later hle h2⟩

/-- What a health authority signs for the test hash `H` of the day `d`: a phone `id` tested positive,
    and `H` is the hash of a key that `id` created, or a corrupt phone spoke for `id` before. -/
def cond (H d : Bytes) (tr : ExecTrace) : Prop :=
  ∃ id dt t5, ActionAt tr t5 (LAction.user (Action.TestPositive id dt)) ∧
    ((∃ k r, H = h(⟪k, d, r, pub "test"⟫) ∧ logged tr (Action.CreateKey id d k)) ∨
      ∃ t6 p, ActionAt tr t6 (LAction.user (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneSend") p)) ∧ t6 < t5)

theorem cond_later {H d : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : cond H d tr1) : cond H d tr2 := by
  obtain ⟨id, dt, t5, h5, h⟩ := h
  refine ⟨id, dt, t5, actionAt_later hle h5, ?_⟩
  rcases h with ⟨k, r, hH, hc⟩ | ⟨t6, p, h6, hlt⟩
  · exact .inl ⟨k, r, hH, logged_later hle hc⟩
  · exact .inr ⟨t6, p, actionAt_later hle h6, hlt⟩

/-- `x` is a backend's key. -/
def bKey (x : Bytes) (tr : ExecTrace) : Prop := ∃ CC, logged tr (Action.BackendInit CC x)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel x := hashL x
  macPred k m tr := ∀ x CC d H, k = node "sk" [x] → m = ⟪CC, d, H, pub "postest"⟫ →
    cond H d tr.erase ∨ bKey x tr.erase
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by
    intro _ _ _ k m tr1 tr2 _ _ hle h x CC d H hk hm
    rcases h x CC d H hk hm with h | ⟨c, h⟩
    · exact .inl (cond_later (Trace.erase.mono tr1 tr2 hle) h)
    · exact .inr ⟨c, logged_later (Trace.erase.mono tr1 tr2 hle) h⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A phone identifier: fresh, secret, with its country as usage. -/
def phoneU (CC : Bytes) : Usage := { type := "Phone", tag := "", data := some CC }

def phoneOk (id CC : Bytes) (tr : ProofTrace) : Prop :=
  isFresh id = true ∧ id.Invariant tr ∧ id.label tr = Label.secret ∧ id.HasUsage (phoneU CC) tr

theorem phoneOk_later {id CC : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : phoneOk id CC tr1) :
    phoneOk id CC tr2 := ⟨h.1, lift3 hle h.2⟩

/-- The key `k` of the phone `id` for the day `d`. -/
def keyOk (id d k : Bytes) (tr : ProofTrace) : Prop :=
  isFresh id = true ∧ k.Invariant tr ∧ k.label tr = keyL id k ∧ logged tr.erase (Action.CreateKey id d k)

theorem labelOk_later {x : Bytes} {L : Label} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : x.Invariant tr1 ∧ x.label tr1 = L) : x.Invariant tr2 ∧ x.label tr2 = L :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

theorem keyOk_later {id d k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOk id d k tr1) :
    keyOk id d k tr2 :=
  ⟨h.1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).2,
    logged_later (Trace.erase.mono _ _ hle) h.2.2.2⟩

/-- A test value `r` of the phone `id` for the day `d`: fresh, or written by the adversary. -/
def testOk (id r d : Bytes) (tr : ProofTrace) : Prop :=
  (r.Invariant tr ∧ r.label tr = rL id d r) ∨
    (logged tr.erase (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneTestDBWrite") ⟪r, d⟫) ∧ r.Publishable tr)

theorem testOk_later {id r d : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : testOk id r d tr1) :
    testOk id r d tr2 := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl (labelOk_later hle h)
  · exact .inr ⟨logged_later (Trace.erase.mono _ _ hle) h1, Bytes.Publishable.mono_fast _ _ _ hle h2⟩

/-- A health authority's key. -/
def haOk (CC x : Bytes) (tr : ProofTrace) : Prop :=
  isFresh x = true ∧ x.Invariant tr ∧ x.label tr = haL CC x ∧ logged tr.erase (Action.HAInit CC x)

theorem haOk_later {CC x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : haOk CC x tr1) : haOk CC x tr2 :=
  ⟨h.1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).2,
    logged_later (Trace.erase.mono _ _ hle) h.2.2.2⟩

/-- A backend's key. -/
def bOk (CC x : Bytes) (tr : ProofTrace) : Prop :=
  isFresh x = true ∧ x.Invariant tr ∧ x.label tr = bL CC x ∧ logged tr.erase (Action.BackendInit CC x)

theorem bOk_later {CC x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : bOk CC x tr1) : bOk CC x tr2 :=
  ⟨h.1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).1, (labelOk_later hle ⟨h.2.1, h.2.2.1⟩).2,
    logged_later (Trace.erase.mono _ _ hle) h.2.2.2⟩

/-- The messages of the channel `!Chan(src, dst, m)`, by origin: a corrupt phone's, a corrupt health
    authority's, a phone's test data, a health authority's notification, a phone's upload. -/
def chanOk (src dst m : Bytes) (tr : ProofTrace) : Prop :=
  (m.Publishable tr ∧ ∃ id, src = ⟪pub "P", id⟫ ∧ isFresh id = true ∧
    logged tr.erase (Action.Corrupt src (pub "CorruptPhoneSend") m)) ∨
  (m.Publishable tr ∧ ∃ CC id, src = ⟪pub "HA", CC⟫ ∧ dst = ⟪pub "P", id⟫ ∧ phoneOk id CC tr ∧
    logged tr.erase (Action.Corrupt src (pub "CorruptHASend") m)) ∨
  (∃ id haCC dayTest r k dayKey, src = ⟪pub "P", id⟫ ∧ isFresh id = true ∧ dst = ⟪pub "HA", haCC⟫ ∧
    m = ⟪pub "testdata", dayTest, r, h(⟪k, dayKey, r, pub "test"⟫), dayKey⟫ ∧
    ⟪k, dayKey, r, pub "test"⟫.Invariant tr ∧ logged tr.erase (Action.CreateKey id dayKey k)) ∨
  (m.Publishable tr ∧ ∃ haCC id dt, src = ⟪pub "HA", haCC⟫ ∧ dst = ⟪pub "P", id⟫ ∧
    logged tr.erase (Action.TestPositive id dt)) ∨
  (∃ id CC AC H k dayKey r, src = ⟪pub "P", id⟫ ∧ isFresh id = true ∧ dst = ⟪pub "B", CC⟫ ∧
    m = ⟪AC, H, k, dayKey, r⟫ ∧ m.Invariant tr ∧ keyOk id dayKey k tr ∧ testOk id r dayKey tr ∧
    ((∃ dt, logged tr.erase (Action.TestPositive id dt)) ∨
      ∃ dc dt, logged tr.erase (Action.Corrupt ⟪pub "HA", CC⟫ (pub "CorruptHASend") ⟪pub "positive", AC, H, dc, dt⟫) ∧
        ⟪pub "positive", AC, H, dc, dt⟫.Publishable tr))

theorem chanOk_later {src dst m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanOk src dst m tr1) :
    chanOk src dst m tr2 := by
  have he := Trace.erase.mono _ _ hle
  rcases h with ⟨hp, id, h1, h2, h3⟩ | ⟨hp, CC, id, h1, h2, h3, h4⟩ |
      ⟨id, haCC, dayTest, r, k, dayKey, h1, h2, h3, h4, h5, h6⟩ | ⟨hp, haCC, id, dt, h1, h2, h3⟩ |
      ⟨id, CC, AC, H, k, dayKey, r, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, id, h1, h2, logged_later he h3⟩
  · exact .inr (.inl ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, CC, id, h1, h2, phoneOk_later hle h3,
      logged_later he h4⟩)
  · exact .inr (.inr (.inl ⟨id, haCC, dayTest, r, k, dayKey, h1, h2, h3, h4,
      Bytes.Invariant.mono_fast _ _ _ hle h5, logged_later he h6⟩))
  · exact .inr (.inr (.inr (.inl ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, haCC, id, dt, h1, h2,
      logged_later he h3⟩)))
  · refine .inr (.inr (.inr (.inr ⟨id, CC, AC, H, k, dayKey, r, h1, h2, h3, h4,
      Bytes.Invariant.mono_fast _ _ _ hle h5, keyOk_later hle h6, testOk_later hle h7, ?_⟩)))
    rcases h8 with ⟨dt, h⟩ | ⟨dc, dt, h, hp⟩
    · exact .inl ⟨dt, logged_later he h⟩
    · exact .inr ⟨dc, dt, logged_later he h, Bytes.Publishable.mono_fast _ _ _ hle hp⟩

/-- A health authority's record of a positive test. -/
def hadbOk (id dt r H d : Bytes) (tr : ProofTrace) : Prop :=
  H.Publishable tr ∧ ∃ t5, ActionAt tr.erase t5 (LAction.user (Action.TestPositive id dt)) ∧
    ((∃ k, H = h(⟪k, d, r, pub "test"⟫) ∧ logged tr.erase (Action.CreateKey id d k)) ∨
      ∃ t6 p, ActionAt tr.erase t6 (LAction.user (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneSend") p)) ∧
        t6 < t5)

theorem hadbOk_later {id dt r H d : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : hadbOk id dt r H d tr1) :
    hadbOk id dt r H d tr2 := by
  have he := Trace.erase.mono _ _ hle
  obtain ⟨hp, t5, h5, h⟩ := h
  refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, t5, actionAt_later he h5, ?_⟩
  rcases h with ⟨k, hH, hc⟩ | ⟨t6, p, h6, hlt⟩
  · exact .inl ⟨k, hH, logged_later he hc⟩
  · exact .inr ⟨t6, p, actionAt_later he h6, hlt⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SpaceTime _ _ eph => eph.Publishable tr
    | .Phone id CC => phoneOk id CC tr
    | .PhoneKey id d k => keyOk id d k tr
    | .PhoneReceived _ _ _ eph => eph.Publishable tr
    | .Chan src dst m => chanOk src dst m tr
    | .PhoneTestDB id r d => testOk id r d tr
    | .HA CC x => haOk CC x tr
    | .HAPubKey CC p => ∃ x, p = pk(x) ∧ haOk CC x tr
    | .HADB _ id _ dt r H d => hadbOk id dt r H d tr
    | .Backend CC x => bOk CC x tr
    | .BackendPubKey _ _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | SpaceTime _ _ eph => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Phone id CC => exact phoneOk_later hle h
    | PhoneKey id d k => exact keyOk_later hle h
    | PhoneReceived _ _ _ eph => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Chan src dst m => exact chanOk_later hle h
    | PhoneTestDB id r d => exact testOk_later hle h
    | HA CC x => exact haOk_later hle h
    | HAPubKey CC p => obtain ⟨x, hp, hx⟩ := h; exact ⟨x, hp, haOk_later hle hx⟩
    | HADB _ id _ dt r H d => exact hadbOk_later hle h
    | Backend CC x => exact bOk_later hle h
    | BackendPubKey _ _ => trivial

/-- `MaliciousUpload`'s first case. -/
def mu1 (idC k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ cc x t1_t t2_t,
    ActionAt tr t1_t (LAction.user (Action.Corrupt ⟪pub "P", idC⟫ (pub "CorruptPhoneKey") k)) ∧
      ActionAt tr t2_t (LAction.user (Action.Corrupt ⟪pub "HA", cc⟫ (pub "CorruptHAState") sk(x))) ∧
        ((∃ id d r t2_t,
            ActionAt tr t2_t
              (LAction.user
                (Action.Corrupt ⟪pub "P", id⟫ (pub "CorruptPhoneSend")
                  ⟪sign_u(sk(x), ⟪cc, d, h(⟪k, d, r, pub "test"⟫), pub "postest"⟫), h(⟪k, d, r, pub "test"⟫), k,
                    d, r⟫))) ∨
          ∃ ty d dc dt r t21 t22,
            ActionAt tr t21 (LAction.user (Action.Corrupt ⟪pub "P", idC⟫ ty ⟪r, d⟫)) ∧
              (ty = pub "CorruptPhoneTestDBWrite" ∨ ty = pub "CorruptPhoneTestDBRead") ∧
                ActionAt tr t22
                  (LAction.user
                    (Action.Corrupt ⟪pub "HA", cc⟫ (pub "CorruptHASend")
                      ⟪pub "positive", sign_u(sk(x), ⟪cc, d, h(⟪k, d, r, pub "test"⟫), pub "postest"⟫),
                        h(⟪k, d, r, pub "test"⟫), dc, dt⟫)))

/-- The lemma's conclusion for the phone `id` and the key `k`. -/
def concl (id k : Bytes) (tr : ExecTrace) : Prop :=
  (∃ dt t3, ActionAt tr t3 (LAction.user (Action.TestPositive id dt))) ∨ mu1 id k tr ∨ mu2 id tr

/-- The lemma's conclusion, or an earlier release of `k`. -/
def conclR (id k : Bytes) (tr : ExecTrace) : Prop :=
  concl id k tr ∨ ∃ c, logged tr (Action.BackendReleaseKey c k)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .HAInit _ x => x = freshAt (tr.length - 1) ∧ 0 < tr.length ∧
        ∀ c y, LAction.user (Action.BackendInit c y) ∉ acts
    | .BackendInit _ x => x = freshAt (tr.length - 1) ∧ 0 < tr.length
    | .CreateKey id d k => k = freshAt (tr.length - 1) ∧ 0 < tr.length ∧ k.Invariant tr ∧ k.label tr = keyL id k ∧
        ∀ id' d' k', LAction.user (Action.CreateKey id' d' k') ∈ acts → id' = id ∧ d' = d ∧ k' = k
    | .BackendReleaseKey _ k => (∀ a b, LAction.user (Action.Restr_Backend_1 a b) ∈ acts → a = b) →
        (∀ a, LAction.user (Action.Restr_Backend_2 a) ∈ acts → a = true()) →
        k.Invariant tr ∧ ((∃ id d, logged tr.erase (Action.CreateKey id d k) ∧ conclR id k tr.erase) ∨
          ∀ id, k.label tr = keyL id k → conclR id k tr.erase)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit


/-! ## Terms -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem hpk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem hsk (xs : List Bytes) : app sig "sk" xs = node "sk" xs := app_free sig_known rfl (by decide)
theorem hsg (xs : List Bytes) : app sig "sign_u" xs = node "sign_u" xs := app_free sig_known rfl (by decide)
theorem hprf (xs : List Bytes) : app sig "prf" xs = node "prf" xs := app_free sig_known rfl (by decide)
theorem hprg (xs : List Bytes) : app sig "prg" xs = node "prg" xs := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_reserved sig_known rfl (by decide) (by decide)

theorem sg_role : AppRoles.role "sign_u" = some .mac := rfl
theorem prf_role : AppRoles.role "prf" = some .kdf := rfl

theorem tag_ne {s t : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub t, b⟫) (hst : s ≠ t) : False :=
  hst (pub_eq_pub.1 (tuple_head h))

theorem tag_snd {s t : String} {a b : Bytes} (h : ⟪pub s, a⟫ = ⟪pub t, b⟫) : a = b := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this.2

theorem h4_inj {a b c d a' b' c' d' : Bytes} (h : h(⟪a, b, c, d⟫) = h(⟪a', b', c', d'⟫)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := (node_inj ((eh _).symm.trans (h.trans (eh _)))).2
  simp only [List.cons.injEq, and_true] at h1
  have := tuple_inj sig_known rfl (by simp) h1
  simp only [List.cons.injEq, and_true] at this
  exact this

/-- A value whose label is corrupt is publishable. -/
theorem pubOf {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr :=
  ⟨hi, fun _ hle _ => (x.label tr).isCorrupt_mono _ _ hle hc⟩

theorem sk_shape (x : Bytes) : shape "sk" [x] = .other := rfl

theorem sk_Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "sk" [x]).Invariant tr :=
  node_Invariant_other (sk_shape x) (by simp [hx])

theorem sk_label (x : Bytes) (tr : ProofTrace) : (node "sk" [x]).label tr = (x.label tr).meet Label.pub := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide), sk_shape]
  rfl

theorem sk_pub {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    (node "sk" [x]).Publishable tr :=
  pubOf (sk_Inv hx) (by rw [sk_label]; simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true]; exact hc)

theorem sk_corrupt {x : Bytes} {tr : ProofTrace} {trL : ExecTrace} (h : ((node "sk" [x]).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL := by
  rw [sk_label] at h
  simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true] at h
  exact h

theorem hash_Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

/-- A hash is corrupt only if its argument is, or by `hashL`. -/
theorem hash_corrupt {x : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (h : ((node "h" [x]).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL ∨ (hashL x).IsCorrupt trL := by
  rw [node_label] at h
  unfold labelRule at h
  rw [if_neg (by decide)] at h
  rcases h with (h | h) | h
  · exact h.elim
  · exact .inl h
  · exact .inr h

theorem hash_pub {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr)
    (hc : (x.label tr).IsCorrupt tr.erase ∨ (hashL x).IsCorrupt tr.erase) : (node "h" [x]).Publishable tr := by
  refine pubOf (hash_Inv hx) ?_
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  rcases hc with h | h
  · exact .inl (.inr h)
  · exact .inr h

/-- The broadcast `prg(prf(k, 'DP3T_HYBRID'), ctr)` is public. -/
theorem eph_pub {k ctr : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hc : isPub ctr = true) :
    prg(prf(k, pub "DP3T_HYBRID"), ctr).Publishable tr := by
  rw [hprg, hprf]
  have hp : (node "prf" [k, pub "DP3T_HYBRID"]).Publishable tr := by
    refine ⟨(node_Invariant_kdf prf_role (by decide) _ tr).2 (by simp [hk, (pub_publishable _ tr).1]), ?_⟩
    rw [node_label_kdf prf_role (by decide)]
    intro trL _ _
    simp only [Label.isCorrupt_join]
    exact .inl trivial
  have hcp := isPub_publishable hc tr
  have hs : shape "prg" [node "prf" [k, pub "DP3T_HYBRID"], ctr] = .other := rfl
  refine ⟨node_Invariant_other hs (by simp [hp.1, hcp.1]), ?_⟩
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide), hs]
  exact foldr_meet_canFlow (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hp.2
    · exact hcp.2)

/-! ### The check `verify_u(pkHA, AC, m) = true` -/

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "verify_u" [.app "pk" [.var 0], .app "sign_u" [.app "sk" [.var 0], .var 1], .var 1],
      .app "true" []⟩] := rfl

theorem rewrite_verify {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "verify_u" [.app "pk" [.var 0], .app "sign_u" [.app "sk" [.var 0], .var 1], .var 1],
      .app "true" []⟩ f args = some b) :
    ∃ y m, args = [node "pk" [y], node "sign_u" [node "sk" [y], m], m] := by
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
      | [y], _, hxs =>
        obtain ⟨t1, ht1, ht2⟩ := matchEquationTerms_cons hxs
        obtain rfl := matchEquationTerms_nil ht2
        rcases matchEquationTerm_var ht1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
        · simp [List.lookup] at hl1
        obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h3
        have hly := matchEquationTerms_length hys
        match ys, hly, hys with
        | [sy, m], _, hys =>
          obtain ⟨u1, hu1, hu2⟩ := matchEquationTerms_cons hys
          obtain ⟨u2, hu3, hu4⟩ := matchEquationTerms_cons hu2
          obtain rfl := matchEquationTerms_nil hu4
          obtain ⟨zs, rfl, hzs⟩ := matchEquationTerm_app hu1
          have hlz := matchEquationTerms_length hzs
          match zs, hlz, hzs with
          | [y'], _, hzs =>
            obtain ⟨v1, hv1, hv2⟩ := matchEquationTerms_cons hzs
            obtain rfl := matchEquationTerms_nil hv2
            rcases matchEquationTerm_var hv1 with ⟨hl2, rfl⟩ | ⟨hl2, -⟩
            rotate_left
            · simp [List.lookup] at hl2
            simp [List.lookup] at hl2
            subst hl2
            rcases matchEquationTerm_var hu3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
            · simp [List.lookup] at hl3
            rcases matchEquationTerm_var h5 with ⟨hl4, rfl⟩ | ⟨hl4, -⟩
            rotate_left
            · simp [List.lookup] at hl4
            simp [List.lookup] at hl4
            subst hl4
            exact ⟨y, m, rfl⟩
  · simp at h

/-- A check `verify_u(p, s, m) = true`: `s` signs `m` with the key `sk(y)` of `p = pk(y)`. -/
theorem app_verify_true {p s m : Bytes} (h : verify_u(p, s, m) = true()) :
    ∃ y, p = node "pk" [y] ∧ s = node "sign_u" [node "sk" [y], m] := by
  rw [htrue] at h
  have hms : (sig.multiset && "verify_u" == "union" || sig.dh && Semantics.Signature.dhSyms.contains "verify_u") = false :=
    rfl
  obtain ⟨hms1, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app at h
  simp only [not_union hms1, hdh, Bool.false_eq_true, ↓reduceIte] at h
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? "verify_u" [p, s, m]) with
  | none => rw [hfs] at h; exact absurd (node_inj h).1 (by decide)
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    rw [sig_rules] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals try (have := rewrite_root rfl hrw; simp at this; done)
    obtain ⟨y, m', he⟩ := rewrite_verify hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨y, rfl, rfl⟩

/-! ### Fresh values: positions and creators -/

theorem prefix_len {trP : ProofTrace} {i : Nat} {a : LAction Action} (h : ActionAt trP.erase i a) :
    (trP.prefix i).length = i := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt ri i _ hri
  rw [Trace.length_erase] at this
  rw [Trace.length_prefix]
  omega

/-- Two events whose actions name the fresh value of the position before them are one event. -/
theorem same_pos {trP : ProofTrace} {i j : Nat} {a b : LAction Action} {v : Bytes}
    (ha : ActionAt trP.erase i a) (hb : ActionAt trP.erase j b)
    (h1 : v = freshAt ((trP.prefix i).length - 1) ∧ 0 < (trP.prefix i).length)
    (h2 : v = freshAt ((trP.prefix j).length - 1) ∧ 0 < (trP.prefix j).length) : i = j := by
  rw [prefix_len ha] at h1
  rw [prefix_len hb] at h2
  have := freshAt_inj (h1.1.symm.trans h2.1)
  omega

/-- **A key's creator is unique.** -/
theorem creator_unique {trP : ProofTrace} (hinv : trP.Invariant) {id d id' d' k : Bytes}
    (h1 : logged trP.erase (Action.CreateKey id d k)) (h2 : logged trP.erase (Action.CreateKey id' d' k)) :
    id = id' := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨ri, hri, -, hp1, hl1, -, -, hu⟩ := act_inv hinv hi
  obtain ⟨ri', hri', hm', hp2, hl2, -⟩ := act_inv hinv hj
  obtain rfl := same_pos hi hj ⟨hp1, hl1⟩ ⟨hp2, hl2⟩
  obtain rfl := eventLoggedAt_unique hri hri'
  exact (hu id' d' k hm').1.symm

/-- A health authority's key is not a backend's key. -/
theorem ha_not_b {trP : ProofTrace} (hinv : trP.Invariant) {CC c x : Bytes}
    (h1 : logged trP.erase (Action.HAInit CC x)) (h2 : logged trP.erase (Action.BackendInit c x)) : False := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨ri, hri, -, hp1, hl1, hn⟩ := act_inv hinv hi
  obtain ⟨ri', hri', hm', hp2, hl2⟩ := act_inv hinv hj
  obtain rfl := same_pos hi hj ⟨hp1, hl1⟩ ⟨hp2, hl2⟩
  obtain rfl := eventLoggedAt_unique hri hri'
  exact hn c x hm'

/-- A phone's country is unique. -/
theorem phone_cc {id CC CC' : Bytes} {tr : ProofTrace} (h1 : phoneOk id CC tr) (h2 : phoneOk id CC' tr) : CC = CC' := by
  have hu : ∀ {C}, phoneOk id C tr → id.usage tr = phoneU C := fun {C} h => by
    rcases h.2.2.2 with hu | hu
    · exact hu
    · have := corrupt_of_canFlow hu
      rw [h.2.2.1] at this
      exact this.elim
  have := (hu h1).symm.trans (hu h2)
  simp only [phoneU, Usage.mk.injEq, Option.some.injEq, true_and] at this
  exact this

/-- What a health authority's signature gives: a positive test of `k`'s creator, or for every phone
    a positive test or `MaliciousUpload`'s second case. -/
theorem cond_res {tr : ExecTrace} {H dayKey k r : Bytes} (hc : cond H dayKey tr) (hH : h(⟪k, dayKey, r, pub "test"⟫) = H) :
    (∃ idv, logged tr (Action.CreateKey idv dayKey k) ∧ ∃ dt t5, ActionAt tr t5 (LAction.user (Action.TestPositive idv dt))) ∨
      ∀ id, concl id k tr := by
  obtain ⟨idv, dt, t5, h5, ⟨k', r', hH', hck⟩ | ⟨t6, p, h6, hlt⟩⟩ := hc
  · rw [← hH] at hH'
    obtain ⟨rfl, -, -, -⟩ := h4_inj hH'
    exact .inl ⟨idv, hck, dt, t5, h5⟩
  · right
    intro id
    by_cases he : idv = id
    · subst he; exact .inl ⟨dt, t5, h5⟩
    · exact .inr (.inr ⟨idv, dt, t5, p, t6, h5, h6, hlt, he⟩)


/-- A public name is not a fresh value. -/
theorem pub_fresh {b : Bytes} (hp : isPub b = true) (hf : isFresh b = true) : False := by
  cases hv : b.view? Random.BytesPart.Functor with
  | none => simp [isFresh, hv] at hf
  | some v =>
    have hb : b = freshValue v.timestamp v.size := by
      have := Bytes.pack_view? Random.BytesPart.Functor b
      rw [hv] at this
      simp only at this
      rw [← this]
      cases v; rfl
    rw [hb] at hp
    simp [isPub, bytes_disjoint.lit_rnd] at hp

theorem mu1_later {id k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : mu1 id k tr1) : mu1 id k tr2 := by
  obtain ⟨cc, x, a, b, ha, hb, h⟩ := h
  refine ⟨cc, x, a, b, actionAt_later hle ha, actionAt_later hle hb, ?_⟩
  rcases h with ⟨id', d, r, c, hc⟩ | ⟨ty, d, dc, dt, r, c1, c2, h1, hty, h2⟩
  · exact .inl ⟨id', d, r, c, actionAt_later hle hc⟩
  · exact .inr ⟨ty, d, dc, dt, r, c1, c2, actionAt_later hle h1, hty, actionAt_later hle h2⟩

/-- **A backend's release** (before its event): the upload's key satisfies its invariant, and the
    lemma's conclusion holds for its creator, or for every phone whose key it is. -/
theorem backend_core {tr : ProofTrace} (hinv : tr.Invariant) {id CC AC H k dayKey r x0 : Bytes}
    (hch : chanOk ⟪pub "P", id⟫ ⟪pub "B", CC⟫ ⟪AC, H, k, dayKey, r⟫ tr) (hha : haOk CC x0 tr)
    (hAC : AC = node "sign_u" [node "sk" [x0], ⟪CC, dayKey, H, pub "postest"⟫])
    (hH : h(⟪k, dayKey, r, pub "test"⟫) = H) :
    k.Invariant tr ∧ ((∃ id d, logged tr.erase (Action.CreateKey id d k) ∧ conclR id k tr.erase) ∨
      ∀ id, k.label tr = keyL id k → conclR id k tr.erase) := by
  have hsig : AC.Publishable tr → cond H dayKey tr.erase ∨ (haL CC x0).IsCorrupt tr.erase := by
    intro hAp
    rw [hAC] at hAp
    rcases mac_inv sg_role (by decide) hAp with hm | hk
    · rcases hm x0 CC dayKey H rfl rfl with hc | ⟨c, hc⟩
      · exact .inl hc
      · exact (ha_not_b hinv hha.2.2.2 hc).elim
    · have := sk_corrupt (corrupt_of_canFlow hk.2)
      rw [hha.2.2.1] at this
      exact .inr this
  have hsign : sign_u(sk(x0), ⟪CC, dayKey, h(⟪k, dayKey, r, pub "test"⟫), pub "postest"⟫) = AC := by
    rw [hH, hsk, hsg, hAC]
  rcases hch with ⟨hp, id', -, -, hlog⟩ | ⟨-, CC0, id0, hsrc, -⟩ | ⟨id0, haCC, dT, r0, k0, dK, -, -, hdst, -⟩ |
      ⟨-, haCC, id0, dt, hsrc, -⟩ | ⟨id', CC', AC', H', k', dayKey', r', hsrc, -, hdst, hm, -, hko, hto, hnot⟩
  · -- a corrupt phone's upload
    have hargs := tuple_args_publishable sig_known rfl hp (by simp)
    have hkp := hargs k (by simp)
    refine ⟨hkp.1, ?_⟩
    rcases hsig (hargs AC (by simp)) with hc | hx
    · rcases cond_res hc hH with ⟨idv, hck, dt, t5, h5⟩ | hall
      · exact .inl ⟨idv, dayKey, hck, .inl (.inl ⟨dt, t5, h5⟩)⟩
      · exact .inr fun id _ => .inl (hall id)
    · right
      intro id0 hl
      have hkc := corrupt_of_canFlow hkp.2
      rw [hl] at hkc
      rcases hkc with ⟨j1, hj1⟩ | ⟨dt, j, hj⟩ | hm2 | ⟨c, hc⟩
      · obtain ⟨j2, hj2⟩ := hx
        obtain ⟨j3, hj3⟩ := hlog
        refine .inl (.inr (.inl ⟨CC, x0, j1, j2, hj1, hj2, .inl ⟨id, dayKey, r, j3, ?_⟩⟩))
        rw [hsign, hH]
        exact hj3
      · exact .inl (.inl ⟨dt, j, hj⟩)
      · exact .inl (.inr (.inr hm2))
      · exact .inr ⟨c, hc⟩
  · exact (tag_ne hsrc (by decide)).elim
  · exact (tag_ne hdst (by decide)).elim
  · exact (tag_ne hsrc (by decide)).elim
  · -- an honest phone's upload
    obtain rfl := tag_snd hsrc
    obtain rfl := tag_snd hdst
    have ht := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
    obtain ⟨-, hkI, hkL, hck⟩ := hko
    refine ⟨hkI, .inl ⟨id, dayKey, hck, ?_⟩⟩
    rcases hnot with ⟨dt, j, hj⟩ | ⟨dc, dt, ⟨j22, hj22⟩, hNp⟩
    · exact .inl (.inl ⟨dt, j, hj⟩)
    · have hNargs := tuple_args_publishable sig_known rfl hNp (by simp)
      rcases hsig (hNargs AC (by simp)) with hc | hx
      · rcases cond_res hc hH with ⟨idv, hck', dt', t5, h5⟩ | hall
        · obtain rfl := creator_unique hinv hck' hck
          exact .inl (.inl ⟨dt', t5, h5⟩)
        · exact .inl (hall id)
      · -- a forged signature on the hash, which is known
        have hHp := hNargs H (by simp)
        rw [← hH, eh] at hHp
        rcases hash_corrupt (corrupt_of_canFlow hHp.2) with htc | ⟨k1, d1, r1, id1, dt1, hx1, hc1, ⟨j, hj⟩⟩
        · have hkc := tuple_corrupt sig_known rfl htc k (by simp)
          have hrc := tuple_corrupt sig_known rfl htc r (by simp)
          rw [hkL] at hkc
          rcases hkc with ⟨j1, hj1⟩ | ⟨dt', j, hj⟩ | hm2 | ⟨c, hc⟩
          · obtain ⟨j2, hj2⟩ := hx
            have hty : ∃ ty, (ty = pub "CorruptPhoneTestDBWrite" ∨ ty = pub "CorruptPhoneTestDBRead") ∧
                logged tr.erase (Action.Corrupt ⟪pub "P", id⟫ ty ⟪r, dayKey⟫) := by
              rcases hto with ⟨-, hrl⟩ | ⟨hw, -⟩
              · rw [hrl] at hrc
                exact ⟨_, .inr rfl, hrc⟩
              · exact ⟨_, .inl rfl, hw⟩
            obtain ⟨ty, hty, j21, hj21⟩ := hty
            refine .inl (.inr (.inl ⟨CC, x0, j1, j2, hj1, hj2, .inr ⟨ty, dayKey, dc, dt, r, j21, j22, hj21, hty, ?_⟩⟩))
            rw [hsign, hH]
            exact hj22
          · exact .inl (.inl ⟨dt', j, hj⟩)
          · exact .inl (.inr (.inr hm2))
          · exact .inr ⟨c, hc⟩
        · have := tuple_inj sig_known rfl (by simp) hx1
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨rfl, rfl, -⟩ := this
          obtain rfl := creator_unique hinv hc1 hck
          exact .inl (.inl ⟨dt1, j, hj⟩)

/-! ## The rules keep the invariant -/

theorem blewr_ok : RuleInvF BLEwr (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In σ.eph)) (by simp [BLEwr])
  simp only [Prem.fact, stateInv_In] at hin
  refine ⟨by simp [eventInv_mkInstance, BLEwr, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BLEwr]⟩⟩
  intro c hc
  simp only [BLEwr, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hin⟩

theorem blerd_ok : RuleInvF BLErd (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SpaceTime σ.place σ.i σ.eph))) (by simp [BLErd])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.eph.Publishable tr := h
  refine ⟨by simp [eventInv_mkInstance, BLErd, ActInv.inv], fun tr' hle _ _ => ⟨by simp [BLErd], ?_⟩⟩
  intro o ho
  simp only [BLErd, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem phoneSetup_ok : RuleInvF PhoneSetup (fun σ _ => (fun _ => Label.secret, phoneU σ.CC)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, PhoneSetup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [PhoneSetup]⟩⟩
  intro c hc
  simp only [PhoneSetup, List.mem_singleton] at hc
  subst hc
  exact ⟨(hfresh 0 (by decide)).1, lift3 hle (hfr 0 (by decide))⟩⟩

theorem phoneDayStart_ok : RuleInvF PhoneDayStart (fun σ _ => (fun v => keyL σ.id v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have hph := hprems (Prem.persistent (LFact.user (Fact.Phone σ.id σ.CC))) (by simp [PhoneDayStart])
  simp only [Prem.fact, stateInv_user] at hph
  have hph : phoneOk σ.id σ.CC tr := hph
  have h0 := hfr 0 (by decide)
  have hf0 := hfresh 0 (by decide)
  have hpos : 0 < tr.length := by
    have := freshAt_wellFormed (hf0.2 ▸ Bytes.wellFormed_of_invariant _ _ h0.1)
    omega
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [PhoneDayStart]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [PhoneDayStart, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · trivial
    · refine ⟨hf0.2.trans (congrArg freshAt (by simp [PhoneDayStart])), hpos, h0.1, h0.2.1, ?_⟩
      intro id' d' k' hm
      simp only [PhoneDayStart, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        LAction.user.injEq, Action.CreateKey.injEq, reduceCtorEq, false_or] at hm
      exact hm
  · intro c hc
    simp only [PhoneDayStart, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨hph.1, h0'.1, h0'.2.1, tr.length, actionAt_of_loggedAt hlog (by simp [PhoneDayStart])⟩⟩

theorem genSendEph_ok : RuleInvF GenSendEph (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.PhoneKey σ.id σ.d σ.k))) (by simp [GenSendEph])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOk σ.id σ.d σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, GenSendEph, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [GenSendEph]⟩⟩
  intro c hc
  simp only [GenSendEph, List.mem_singleton] at hc
  subst hc
  exact eph_pub (keyOk_later hle hk).2.1 hwf.2.2.2.2.2⟩

theorem recvEph_ok : RuleInvF RecvEph (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SpaceTime σ.place σ.i σ.eph))) (by simp [RecvEph])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.eph.Publishable tr := h
  refine ⟨by simp [eventInv_mkInstance, RecvEph, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [RecvEph]⟩⟩
  intro c hc
  simp only [RecvEph, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem atRisk_ok : RuleInvF AtRisk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, AtRisk, ActInv.inv], fun _ _ _ _ => ⟨by simp [AtRisk], by simp [AtRisk]⟩⟩⟩

theorem corruptPhoneKey_ok : RuleInvF CorruptPhoneKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.PhoneKey σ.id σ.d σ.k))) (by simp [CorruptPhoneKey])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOk σ.id σ.d σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneKey, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [CorruptPhoneKey], ?_⟩⟩
  intro o ho
  simp only [CorruptPhoneKey, List.mem_singleton] at ho
  subst ho
  have hk' := keyOk_later hle hk
  refine pubOf hk'.2.1 ?_
  rw [hk'.2.2.1]
  exact .inl ⟨tr.length, actionAt_of_loggedAt hlog (by simp [CorruptPhoneKey])⟩⟩

theorem corruptPhoneReceived_ok : RuleInvF CorruptPhoneReceived (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.PhoneReceived σ.id σ.day σ.i σ.eph)))
    (by simp [CorruptPhoneReceived])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.eph.Publishable tr := h
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneReceived, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [CorruptPhoneReceived], ?_⟩⟩
  intro o ho
  simp only [CorruptPhoneReceived, List.mem_singleton] at ho
  subst ho
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem corruptPhoneSend_ok : RuleInvF CorruptPhoneSend (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In σ.m)) (by simp [CorruptPhoneSend])
  have hph := hprems (Prem.persistent (LFact.user (Fact.Phone σ.id σ.CC))) (by simp [CorruptPhoneSend])
  simp only [Prem.fact, stateInv_In, stateInv_user] at hin hph
  have hph : phoneOk σ.id σ.CC tr := hph
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneSend, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [CorruptPhoneSend]⟩⟩
  intro c hc
  simp only [CorruptPhoneSend, List.mem_singleton] at hc
  subst hc
  exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle hin, σ.id, rfl, hph.1,
    tr.length, actionAt_of_loggedAt hlog (by simp [CorruptPhoneSend])⟩⟩

theorem corruptPhoneReceive_ok : RuleInvF CorruptPhoneReceive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Chan ⟪σ.type, σ.party⟫ ⟪pub "P", σ.id⟫ σ.m)))
    (by simp [CorruptPhoneReceive])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanOk ⟪σ.type, σ.party⟫ ⟪pub "P", σ.id⟫ σ.m tr := h
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneReceive, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [CorruptPhoneReceive], ?_⟩⟩
  intro o ho
  simp only [CorruptPhoneReceive, List.mem_singleton] at ho
  subst ho
  refine Bytes.Publishable.mono_fast _ _ _ hle ?_
  rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, _, _, _, _, _, hdst, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hdst, _⟩
  · exact hp
  · exact hp
  · exact (tag_ne hdst (by decide)).elim
  · exact hp
  · exact (tag_ne hdst (by decide)).elim⟩

theorem dbRead_ok : RuleInvF CorruptPhoneTestDBRead (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.PhoneTestDB σ.id σ.r σ.i))) (by simp [CorruptPhoneTestDBRead])
  simp only [Prem.fact, stateInv_user] at h
  have h : testOk σ.id σ.r σ.i tr := h
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneTestDBRead, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [CorruptPhoneTestDBRead], ?_⟩⟩
  intro o ho
  simp only [CorruptPhoneTestDBRead, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, isPub_publishable hwf.2.2.1 tr'⟩
  rcases testOk_later hle h with ⟨hi, hl⟩ | ⟨-, hp⟩
  · refine pubOf hi ?_
    rw [hl]
    exact ⟨tr.length, actionAt_of_loggedAt hlog (by simp [CorruptPhoneTestDBRead])⟩
  · exact hp⟩

theorem dbWrite_ok : RuleInvF CorruptPhoneTestDBWrite (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In ⟪σ.r, σ.i⟫)) (by simp [CorruptPhoneTestDBWrite])
  simp only [Prem.fact, stateInv_In] at hin
  refine ⟨by simp [eventInv_mkInstance, CorruptPhoneTestDBWrite, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [CorruptPhoneTestDBWrite]⟩⟩
  intro c hc
  simp only [CorruptPhoneTestDBWrite, List.mem_singleton] at hc
  subst hc
  exact .inr ⟨⟨tr.length, actionAt_of_loggedAt hlog (by simp [CorruptPhoneTestDBWrite])⟩,
    tuple_args_publishable sig_known rfl (Bytes.Publishable.mono_fast _ _ _ hle hin) (by simp) σ.r (by simp)⟩⟩

theorem haInit_ok : RuleInvF HealthAuthorityInit (fun σ _ => (fun v => haL σ.CC v, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ _
  have h0 := hfr 0 (by decide)
  have hf0 := hfresh 0 (by decide)
  have hpos : 0 < tr.length := by
    have := freshAt_wellFormed (hf0.2 ▸ Bytes.wellFormed_of_invariant _ _ h0.1)
    omega
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [HealthAuthorityInit, List.mem_singleton] at ha
    subst ha
    refine ⟨hf0.2.trans (congrArg freshAt (by simp [HealthAuthorityInit])), hpos, ?_⟩
    intro c y hm
    simp [HealthAuthorityInit] at hm
  have h0' := lift3 hle h0
  have hha : haOk σ.CC (HealthAuthorityInit.x fr) tr' :=
    ⟨hf0.1, h0'.1, h0'.2.1, tr.length, actionAt_of_loggedAt hlog (by simp [HealthAuthorityInit])⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [HealthAuthorityInit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hha
    · exact ⟨_, rfl, hha⟩
  · intro o ho
    simp only [HealthAuthorityInit, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hwf tr', by rw [hpk]; exact pk_publishable h0'.1⟩⟩

theorem pTest_ok : RuleInvF PTest (fun σ _ => (fun v => rL σ.id σ.dayKey v, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hph := hprems (Prem.persistent (LFact.user (Fact.Phone σ.id σ.phoneCC))) (by simp [PTest])
  have hk := hprems (Prem.persistent (LFact.user (Fact.PhoneKey σ.id σ.dayKey σ.k))) (by simp [PTest])
  simp only [Prem.fact, stateInv_user] at hph hk
  have hph : phoneOk σ.id σ.phoneCC tr := hph
  have hk : keyOk σ.id σ.dayKey σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, PTest, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [PTest]⟩⟩
  have h0' := lift3 hle (hfr 0 (by decide))
  have hk' := keyOk_later hle hk
  intro c hc
  simp only [PTest, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine .inr (.inr (.inl ⟨σ.id, σ.haCC, σ.dayTest, PTest.r fr, σ.k, σ.dayKey, rfl, hph.1, rfl, rfl, ?_, hk'.2.2.2⟩))
    refine tuple_Invariant sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hk'.2.1, (isPub_publishable hwf.2.2.2.2.1 tr').1, h0'.1, (pub_publishable _ tr').1⟩
  · exact .inl ⟨h0'.1, h0'.2.1⟩⟩

theorem haTestPositive_ok : RuleInvF HATestPositive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Chan ⟪pub "P", σ.id⟫ ⟪pub "HA", σ.haCC⟫
    ⟪pub "testdata", σ.dayTest, σ.r, σ.H_t, σ.dayKey⟫))) (by simp [HATestPositive])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanOk ⟪pub "P", σ.id⟫ ⟪pub "HA", σ.haCC⟫ ⟪pub "testdata", σ.dayTest, σ.r, σ.H_t, σ.dayKey⟫ tr := h
  refine ⟨by simp [eventInv_mkInstance, HATestPositive, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [HATestPositive]⟩⟩
  have he := Trace.erase.mono _ _ hle
  have hT : ActionAt tr'.erase tr.length (LAction.user (Action.TestPositive σ.id σ.dayTest)) :=
    actionAt_of_loggedAt hlog (by simp [HATestPositive])
  intro c hc
  simp only [HATestPositive, List.mem_singleton] at hc
  subst hc
  rcases h with ⟨hp, -, -, -, ⟨j, hj⟩⟩ | ⟨-, CC0, id0, hsrc, -⟩ | ⟨id0, haCC, dT, r0, k0, dK, hsrc, -, -, hm, hti, hck⟩ |
      ⟨_, haCC, id0, dt, hsrc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hdst, _⟩
  · refine ⟨Bytes.Publishable.mono_fast _ _ _ hle
      (tuple_args_publishable sig_known rfl hp (by simp) σ.H_t (by simp)), tr.length, hT, .inr ⟨j, _, actionAt_later he hj, ?_⟩⟩
    obtain ⟨ri, hri, -⟩ := hj
    have := Trace.lt_length_of_eventLoggedAt ri j _ hri
    rwa [Trace.length_erase] at this
  · exact (tag_ne hsrc (by decide)).elim
  · obtain rfl := tag_snd hsrc
    have ht := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at ht
    obtain ⟨rfl, rfl, hHt, rfl⟩ := ht
    have hck' := logged_later he hck
    refine ⟨?_, tr.length, hT, .inl ⟨k0, hHt, hck'⟩⟩
    rw [hHt, eh]
    exact hash_pub (Bytes.Invariant.mono_fast _ _ _ hle hti) (.inr ⟨k0, σ.dayKey, σ.r, σ.id, σ.dayTest, rfl, hck', _, hT⟩)
  · exact (tag_ne hsrc (by decide)).elim
  · exact (tag_ne hdst (by decide)).elim⟩

theorem haTestNotification_ok : RuleInvF HATestNotification (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hha := hprems (Prem.persistent (LFact.user (Fact.HA σ.haCC σ.x))) (by simp [HATestNotification])
  have hdb := hprems (Prem.linear (LFact.user (Fact.HADB σ.haCC σ.id σ.dayContag σ.dayTest σ.r σ.H σ.dayKey)))
    (by simp [HATestNotification])
  simp only [Prem.fact, stateInv_user] at hha hdb
  have hha : haOk σ.haCC σ.x tr := hha
  have hdb : hadbOk σ.id σ.dayTest σ.r σ.H σ.dayKey tr := hdb
  refine ⟨by simp [eventInv_mkInstance, HATestNotification, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [HATestNotification]⟩⟩
  intro c hc
  simp only [HATestNotification, List.mem_singleton] at hc
  subst hc
  have hha' := haOk_later hle hha
  obtain ⟨hHp, t5, h5, halt⟩ := hadbOk_later hle hdb
  refine .inr (.inr (.inr (.inl ⟨?_, σ.haCC, σ.id, σ.dayTest, rfl, rfl, t5, h5⟩)))
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨pub_publishable _ _, ?_, hHp, isPub_publishable hwf.2.2.2.1 tr', isPub_publishable hwf.2.2.2.2.1 tr'⟩
  dsimp only [HATestNotification.AC, HATestNotification.mAC]
  rw [hsg, hsk]
  have hmI : ⟪σ.haCC, σ.dayKey, σ.H, pub "postest"⟫.Invariant tr' := by
    refine tuple_Invariant sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(isPub_publishable hwf.1 tr').1, (isPub_publishable hwf.2.2.2.2.2.2.2 tr').1, hHp.1,
      (pub_publishable _ tr').1⟩
  refine mac_publishable sg_role (by decide) (sk_Inv hha'.2.1) hmI (.inl ?_)
  intro x' CC' d H' hk hm
  obtain rfl : σ.x = x' := by
    have := (node_inj hk).2
    simp only [List.cons.injEq, and_true] at this
    exact this
  have ht := tuple_inj sig_known rfl (by simp) hm
  simp only [List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl, rfl, -⟩ := ht
  exact .inl ⟨σ.id, σ.dayTest, t5, h5, halt.imp (fun ⟨k, h1, h2⟩ => ⟨k, σ.r, h1, h2⟩) id⟩⟩

theorem phoneReleaseKey_ok : RuleInvF PhoneReleaseKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hph := hprems (Prem.persistent (LFact.user (Fact.Phone σ.id σ.CC))) (by simp [PhoneReleaseKey])
  have hk := hprems (Prem.persistent (LFact.user (Fact.PhoneKey σ.id σ.dayKey σ.k))) (by simp [PhoneReleaseKey])
  have hto := hprems (Prem.persistent (LFact.user (Fact.PhoneTestDB σ.id σ.r σ.dayKey))) (by simp [PhoneReleaseKey])
  have hn := hprems (Prem.persistent (LFact.user (Fact.Chan ⟪pub "HA", σ.haCC⟫ ⟪pub "P", σ.id⟫
    ⟪pub "positive", σ.AC, σ.H, σ.dayContag, σ.dayTest⟫))) (by simp [PhoneReleaseKey])
  simp only [Prem.fact, stateInv_user] at hph hk hto hn
  have hph : phoneOk σ.id σ.CC tr := hph
  have hk : keyOk σ.id σ.dayKey σ.k tr := hk
  have hto : testOk σ.id σ.r σ.dayKey tr := hto
  have hn : chanOk ⟪pub "HA", σ.haCC⟫ ⟪pub "P", σ.id⟫ ⟪pub "positive", σ.AC, σ.H, σ.dayContag, σ.dayTest⟫ tr := hn
  refine ⟨by simp [eventInv_mkInstance, PhoneReleaseKey, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [PhoneReleaseKey]⟩⟩
  intro c hc
  simp only [PhoneReleaseKey, List.mem_singleton] at hc
  subst hc
  -- the notification: a corrupt authority's or an honest one's
  have hnot : ∃ N : Bytes, N = ⟪pub "positive", σ.AC, σ.H, σ.dayContag, σ.dayTest⟫ ∧ N.Publishable tr ∧
      ((∃ dt, logged tr.erase (Action.TestPositive σ.id dt)) ∨
        logged tr.erase (Action.Corrupt ⟪pub "HA", σ.CC⟫ (pub "CorruptHASend") N)) := by
    rcases hn with ⟨_, _, hsrc, _⟩ | ⟨hp, CC0, id0, hsrc, hdst, hph0, hlog⟩ | ⟨_, _, _, _, _, _, _, _, hdst, _⟩ |
        ⟨hp, haCC, id0, dt, _, hdst, hT⟩ | ⟨_, _, _, _, _, _, _, _, _, hdst, _⟩
    · exact (tag_ne hsrc (by decide)).elim
    · obtain rfl := tag_snd hsrc
      obtain rfl := tag_snd hdst
      rw [phone_cc hph0 hph] at hlog
      exact ⟨_, rfl, hp, .inr hlog⟩
    · exact (tag_ne hdst (by decide)).elim
    · obtain rfl := tag_snd hdst
      exact ⟨_, rfl, hp, .inl ⟨dt, hT⟩⟩
    · exact (tag_ne hdst (by decide)).elim
  obtain ⟨N, rfl, hNp, hnot⟩ := hnot
  have hNargs := tuple_args_publishable sig_known rfl hNp (by simp)
  have hk' := keyOk_later hle hk
  have hto' := testOk_later hle hto
  have hrI : σ.r.Invariant tr' := by
    rcases hto' with ⟨hi, -⟩ | ⟨-, hp⟩
    · exact hi
    · exact hp.1
  have he := Trace.erase.mono _ _ hle
  refine .inr (.inr (.inr (.inr ⟨σ.id, σ.CC, σ.AC, σ.H, σ.k, σ.dayKey, σ.r, rfl, hph.1, rfl, rfl, ?_, hk', hto', ?_⟩)))
  · show (⟪σ.AC, σ.H, σ.k, σ.dayKey, σ.r⟫ : Bytes).Invariant tr'
    refine tuple_Invariant sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle (hNargs σ.AC (by simp)).1,
      Bytes.Invariant.mono_fast _ _ _ hle (hNargs σ.H (by simp)).1, hk'.2.1,
      (isPub_publishable hwf.2.2.1 tr').1, hrI⟩
  · rcases hnot with ⟨dt, hT⟩ | hlog
    · exact .inl ⟨dt, logged_later he hT⟩
    · exact .inr ⟨σ.dayContag, σ.dayTest, logged_later he hlog, Bytes.Publishable.mono_fast _ _ _ hle hNp⟩⟩

theorem backendInit_ok : RuleInvF BackendInit (fun σ _ => (fun v => bL σ.CC v, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ _
  have h0 := hfr 0 (by decide)
  have hf0 := hfresh 0 (by decide)
  have hpos : 0 < tr.length := by
    have := freshAt_wellFormed (hf0.2 ▸ Bytes.wellFormed_of_invariant _ _ h0.1)
    omega
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [BackendInit, List.mem_singleton] at ha
    subst ha
    exact ⟨hf0.2.trans (congrArg freshAt (by simp [BackendInit])), hpos⟩
  have h0' := lift3 hle h0
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [BackendInit, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hf0.1, h0'.1, h0'.2.1, tr.length, actionAt_of_loggedAt hlog (by simp [BackendInit])⟩
    · trivial
  · intro o ho
    simp only [BackendInit, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0'.1⟩

theorem backend_ok : RuleInvF Backend (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf hinv _ _ _ hprems
  have hch := hprems (Prem.persistent (LFact.user (Fact.Chan ⟪pub "P", σ.id⟫ ⟪pub "B", σ.CC⟫
    ⟪σ.AC, σ.H, Backend.mBA σ fr⟫))) (by simp [Backend])
  have hpk' := hprems (Prem.persistent (LFact.user (Fact.HAPubKey σ.CC σ.pkHA))) (by simp [Backend])
  have hb := hprems (Prem.persistent (LFact.user (Fact.Backend σ.CCp σ.x))) (by simp [Backend])
  simp only [Prem.fact, stateInv_user] at hch hpk' hb
  have hch : chanOk ⟪pub "P", σ.id⟫ ⟪pub "B", σ.CC⟫ ⟪σ.AC, σ.H, σ.k, σ.dayKey, σ.r⟫ tr := hch
  have hpk' : ∃ x, σ.pkHA = pk(x) ∧ haOk σ.CC x tr := hpk'
  have hb : bOk σ.CCp σ.x tr := hb
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [Backend], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Backend, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hr1 hr2
      have hH := hr1 (h(⟪σ.k, σ.dayKey, σ.r, pub "test"⟫)) σ.H (by simp [Backend])
      have hv := hr2 (verify_u(σ.pkHA, σ.AC, ⟪σ.CC, σ.dayKey, σ.H, pub "postest"⟫)) (by simp [Backend])
      obtain ⟨y, hy, hAC⟩ := app_verify_true hv
      obtain ⟨x0, hx0, hha⟩ := hpk'
      rw [hx0, hpk] at hy
      obtain rfl : x0 = y := by
        have := (node_inj hy).2
        simp only [List.cons.injEq, and_true] at this
        exact this
      exact backend_core hinv hch hha hAC hH
    all_goals trivial
  · intro o ho
    simp only [Backend, List.mem_singleton] at ho
    subst ho
    have he := Trace.erase.mono _ _ hle
    have hkp : σ.k.Publishable tr' := by
      rcases hch with ⟨hp, _⟩ | ⟨_, CC0, id0, hsrc, _⟩ | ⟨_, _, _, _, _, _, _, _, hdst, _⟩ | ⟨_, haCC, id0, dt, hsrc, _⟩ |
          ⟨id', CC', AC', H', k', dayKey', r', -, -, -, hm, -, hko, -⟩
      · exact Bytes.Publishable.mono_fast _ _ _ hle (tuple_args_publishable sig_known rfl hp (by simp) σ.k (by simp))
      · exact (tag_ne hsrc (by decide)).elim
      · exact (tag_ne hdst (by decide)).elim
      · exact (tag_ne hsrc (by decide)).elim
      · have ht := tuple_inj sig_known rfl (by simp) hm
        simp only [List.cons.injEq, and_true] at ht
        obtain ⟨-, -, rfl, -, -⟩ := ht
        have hk' := keyOk_later hle hko
        refine pubOf hk'.2.1 ?_
        rw [hk'.2.2.1]
        exact .inr (.inr (.inr ⟨σ.CCp, tr.length, actionAt_of_loggedAt hlog (by simp [Backend])⟩))
    have hb' := bOk_later hle hb
    have heI : (Backend.entry σ fr).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨isPub_publishable hwf.2.2.2.2.2.2.2.2.1 tr', hkp, isPub_publishable hwf.2.2.2.2.2.1 tr',
        isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.1 tr'⟩
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨heI, ?_⟩
    rw [hsg, hsk]
    refine mac_publishable sg_role (by decide) (sk_Inv hb'.2.1) heI.1 (.inl ?_)
    intro x' CC' d H' hk _
    obtain rfl : σ.x = x' := by
      have := (node_inj hk).2
      simp only [List.cons.injEq, and_true] at this
      exact this
    exact .inr ⟨σ.CCp, hb'.2.2.2⟩⟩

theorem corruptHAState_ok : RuleInvF CorruptHAState (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hha := hprems (Prem.persistent (LFact.user (Fact.HA σ.CC σ.x))) (by simp [CorruptHAState])
  simp only [Prem.fact, stateInv_user] at hha
  have hha : haOk σ.CC σ.x tr := hha
  refine ⟨by simp [eventInv_mkInstance, CorruptHAState, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [CorruptHAState], ?_⟩⟩
  intro o ho
  simp only [CorruptHAState, List.mem_singleton] at ho
  subst ho
  have hha' := haOk_later hle hha
  rw [hsk]
  refine sk_pub hha'.2.1 ?_
  rw [hha'.2.2.1]
  exact ⟨tr.length, actionAt_of_loggedAt hlog (by simp [CorruptHAState])⟩⟩

theorem corruptHASend_ok : RuleInvF CorruptHASend (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hin := hprems (Prem.linear (LFact.In σ.m)) (by simp [CorruptHASend])
  have hph := hprems (Prem.persistent (LFact.user (Fact.Phone σ.id σ.CC))) (by simp [CorruptHASend])
  simp only [Prem.fact, stateInv_In, stateInv_user] at hin hph
  have hph : phoneOk σ.id σ.CC tr := hph
  refine ⟨by simp [eventInv_mkInstance, CorruptHASend, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [CorruptHASend]⟩⟩
  intro c hc
  simp only [CorruptHASend, List.mem_singleton] at hc
  subst hc
  exact .inr (.inl ⟨Bytes.Publishable.mono_fast _ _ _ hle hin, σ.CC, σ.id, rfl, rfl, phoneOk_later hle hph,
    tr.length, actionAt_of_loggedAt hlog (by simp [CorruptHASend])⟩)⟩

theorem corruptBState_ok : RuleInvF CorruptBState (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have hb := hprems (Prem.persistent (LFact.user (Fact.Backend σ.CC σ.x))) (by simp [CorruptBState])
  simp only [Prem.fact, stateInv_user] at hb
  have hb : bOk σ.CC σ.x tr := hb
  refine ⟨by simp [eventInv_mkInstance, CorruptBState, ActInv.inv],
    fun tr' hle _ hlog => ⟨by simp [CorruptBState], ?_⟩⟩
  intro o ho
  simp only [CorruptBState, List.mem_singleton] at ho
  subst ho
  have hb' := bOk_later hle hb
  rw [hsk]
  refine sk_pub hb'.2.1 ?_
  rw [hb'.2.2.1]
  exact ⟨tr.length, actionAt_of_loggedAt hlog (by simp [CorruptBState])⟩⟩

theorem corruptBReceive_ok : RuleInvF CorruptBReceive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Chan ⟪σ.type, σ.party⟫ ⟪pub "B", σ.CC⟫ σ.m)))
    (by simp [CorruptBReceive])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanOk ⟪σ.type, σ.party⟫ ⟪pub "B", σ.CC⟫ σ.m tr := h
  refine ⟨by simp [eventInv_mkInstance, CorruptBReceive, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [CorruptBReceive], ?_⟩⟩
  intro o ho
  simp only [CorruptBReceive, List.mem_singleton] at ho
  subst ho
  refine Bytes.Publishable.mono_fast _ _ _ hle ?_
  rcases h with ⟨hp, _⟩ | ⟨_, _, _, _, hdst, _⟩ | ⟨_, _, _, _, _, _, _, _, hdst, _⟩ | ⟨_, _, _, _, _, hdst, _⟩ |
      ⟨id', -, -, -, -, -, -, hsrc, hfr, -⟩
  · exact hp
  · exact (tag_ne hdst (by decide)).elim
  · exact (tag_ne hdst (by decide)).elim
  · exact (tag_ne hdst (by decide)).elim
  · have := tuple_inj sig_known rfl (by simp) hsrc
    simp only [List.cons.injEq, and_true] at this
    have hp : isPub σ.party = true := hwf.2.1
    rw [this.2] at hp
    exact (pub_fresh hp hfr).elim⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, blewr_ok⟩
  · exact ⟨_, blerd_ok⟩
  · exact ⟨_, phoneSetup_ok⟩
  · exact ⟨_, phoneDayStart_ok⟩
  · exact ⟨_, genSendEph_ok⟩
  · exact ⟨_, recvEph_ok⟩
  · exact ⟨_, atRisk_ok⟩
  · exact ⟨_, corruptPhoneKey_ok⟩
  · exact ⟨_, corruptPhoneReceived_ok⟩
  · exact ⟨_, corruptPhoneSend_ok⟩
  · exact ⟨_, corruptPhoneReceive_ok⟩
  · exact ⟨_, dbRead_ok⟩
  · exact ⟨_, dbWrite_ok⟩
  · exact ⟨_, haInit_ok⟩
  · exact ⟨_, pTest_ok⟩
  · exact ⟨_, haTestPositive_ok⟩
  · exact ⟨_, haTestNotification_ok⟩
  · exact ⟨_, phoneReleaseKey_ok⟩
  · exact ⟨_, backendInit_ok⟩
  · exact ⟨_, backend_ok⟩
  · exact ⟨_, corruptHAState_ok⟩
  · exact ⟨_, corruptHASend_ok⟩
  · exact ⟨_, corruptBState_ok⟩
  · exact ⟨_, corruptBReceive_ok⟩

/-! ## The lemma -/

/-- A label of a value at a prefix, on the full trace. -/
theorem label_full {trP : ProofTrace} {i : Nat} {x : Bytes} {L : Label}
    (h : x.Invariant (trP.prefix i) ∧ x.label (trP.prefix i) = L) : x.label trP = L := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2

/-- **`upload_auth`**: a released key of a phone was uploaded after the phone's positive test, or
    maliciously. A backend's release has the conclusion for the key's creator, or an earlier
    release of the key, which has it by induction. -/
theorem upload_auth_proof : upload_auth := by
  intro tr h _ hres ccB idC k t1 t2 daykey ⟨hi, hc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri2, hri2, -, -, -, hkI2, hkL2, -⟩ := act_inv hinv hc
  have hkL : k.label trP = keyL idC k := label_full ⟨hkI2, hkL2⟩
  suffices H : ∀ n t ccB', t < n → ActionAt trP.erase t (LAction.user (Action.BackendReleaseKey ccB' k)) →
      (∃ dt t3, ActionAt trP.erase t3 (LAction.user (Action.TestPositive idC dt)) ∧ t3 < t) ∨
        mu1 idC k trP.erase ∨ mu2 idC trP.erase from H (t1 + 1) t1 ccB (by omega) hi
  intro n
  induction n with
  | zero => intro t _ h; omega
  | succ n ih =>
    intro t ccB' htn ht
    obtain ⟨ri, hri, -, hB⟩ := act_inv hinv ht
    obtain ⟨hkI, hcase⟩ := hB (fun a b hm => hres.2.2.2.2.1 a b t ⟨ri, hri, hm⟩)
      (fun a hm => hres.2.2.2.2.2.1 a t ⟨ri, hri, hm⟩)
    have hcl : conclR idC k (trP.prefix t).erase := by
      rcases hcase with ⟨id, d, ⟨j, hj⟩, hcl⟩ | hall
      · obtain rfl := creator_unique hinv ⟨j, actionAt_later (prefix_erase_le trP t) hj⟩ ⟨t2, hc⟩
        exact hcl
      · exact hall idC (by rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkI)]; exact hkL)
    rw [Trace.erase_prefix] at hcl
    rcases hcl with (⟨dt, t3, h3⟩ | hm1 | hm2) | ⟨c, j, hj⟩
    · exact .inl ⟨dt, t3, (actionAt_prefix h3).2, (actionAt_prefix h3).1⟩
    · exact .inr (.inl (mu1_later (Trace.prefix_le _ _) hm1))
    · exact .inr (.inr (mu2_later (Trace.prefix_le _ _) hm2))
    · obtain ⟨hjt, hj'⟩ := actionAt_prefix hj
      rcases ih j c (by omega) hj' with ⟨dt, t3, h3, hlt⟩ | h | h
      · exact .inl ⟨dt, t3, h3, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

end DP3T
