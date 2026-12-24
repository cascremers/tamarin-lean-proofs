/-
  Design document §14 item 38 (D204, D205): `Session_Key_Secrecy_PFS` of
  `examples/csf26-ac/multiset-UD/bilinear/Joux.spthy` (and its identical copy in `fast/`), the copy whose
  multiset union is the user-defined AC symbol `add`, with Bob DyLean's labels: the proof of
  `Distribution/examples/ake/bilinear/Joux/Proofs.lean` ported (`scripts/port_ac_multiset.py`; `KnownEqsAC` and the `_ac` proof
  setup). `BPLabels.lean`'s `normal_ugood_bp` (normal forms with Diffie-Hellman and bilinear pairing are
  good) is restated here for `add` (`normal_ugood_bpA`, with the `UGoodA_*` lemmas), the original's `let`
  `Proto1.hkA` is defined (the printed rule writes it out), and the conclusion's disjunctions nest to the
  left. The original's description follows.
-/
/-
  Design document §14 item 33 (step 4, D153) and §16: `Session_Key_Secrecy_PFS` of
  `examples/ake/bilinear/Joux.spthy` (Joux's tripartite key agreement with signatures, perfect
  forward secrecy), proven with Bob DyLean's methodology and the label rule of points.

  The protocol: `A` sends `pmult(~ekA, 'P')`, signed with its long-term key together with its
  group `B + C`; it accepts the key `em(XB, XC)^~ekA` for points `XB`, `XC` signed by `B` and `C`.

  The labels, usages and predicates:
  * a long-term key of `A` is corrupt once `LtkReveal(A)` is logged, with usage `ltkUsage A`;
  * an ephemeral scalar is secret (never revealed), with usage `ekUsage`;
  * points (`AppPreds.ptPub`, D153): `pmult(~x, 'P')` of one atom is public, as every party sends
    its point; a pairing power `em(P, Q)^f` is public for a product `f` of two such scalars
    (`dhPub := DefaultPub2`), as the attacker pairs two public points;
  * the signature predicate of `A`'s key: `<A, U, pmult(x, 'P')>` for an honest scalar `x`.
  An honest key is `em(pmult(xb, 'P'), pmult(xc, 'P'))^ekA = em('P', 'P')^(ekA*xb*xc)`, a pairing
  power of three secret atoms: secret (`exp_three_secret`); unless the long-term key of `B` or `C`
  was corrupt when the signature was checked, i.e. revealed before the session key. Perfect forward
  secrecy is in the label: a later reveal does not make the key publishable.

  The lemma binds `B` and `C` below the multiset union (`SessionKey(A, B + C, k)`): the union of two
  normal forms that equals the union of two public names has these elements (`union2_eqN`, with
  `normal_ugood_bp`).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` and
  `TraceDisjoint` (design document §17).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.BPLabels
import Distribution.examples.csf26_ac.Shared.ACJoux
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BPLabels

open DY Tamarin
open Tamarin.Notation

namespace Joux

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `X`'s long-term keys: corrupt once `LtkReveal(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkReveal X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (X : Bytes) : Usage := { type := "JouxLtk", tag := "", data := some X }
def ekUsage : Usage := { type := "JouxEk", tag := "", data := none }

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- An ephemeral scalar of an honest party: secret, with usage `ekUsage`. -/
def ephOk (x : Bytes) (tr : ProofTrace) : Prop :=
  x.WellFormed tr ∧ x.label tr = Label.secret ∧ x.HasUsage ekUsage tr

/-- The message signed by `A`: `<A, U, pmult(x, 'P')>` with an honest scalar `x`. -/
def form (A m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ U x, m = ⟪A, U, node "pmult" [x, pub "P"]⟫ ∧ ephOk x tr

end Forms

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = ltkUsage A → form A m tr
  commit _ := False
  hashPred _ _ := False
  dhPub f := Label.ofProp (DefaultPub2 f)
  ptPub := some (fun _ f => Label.ofProp (DefaultPub f))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    obtain ⟨U, x, rfl, hw, hlb, hu⟩ := h A hA
    exact ⟨U, x, rfl, Bytes.WellFormed.mono _ _ _ hle hw, by rw [← Bytes.label.mono x tr1 tr2 hle hw]; exact hlb,
      Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .PState _ _ x => x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage ekUsage tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact lift3 hle h
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | PState A U x => exact lift3 hle h

/-- A session key of the group `U` is secret, unless `U` is `B + C` and the long-term key of `B` or
    `C` is corrupt. -/
def keyInv (U k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ (k.label tr = Label.secret ∨
    ∃ B C, U = add(B, C) ∧ isPub B = true ∧ isPub C = true ∧
      ((ltkLabel B).IsCorrupt tr.erase ∨ (ltkLabel C).IsCorrupt tr.erase))

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SessionKey _ U k => keyInv U k tr
    | _ => True

#tamarin_proof_trace_invariant_ac

/-- The products of two default public scalars are closed under dropping known atoms. -/
instance : Tamarin.DHDrop := ⟨fun tr _ => Tamarin.dhDropAt_default2 (fun _ => rfl) tr⟩

/-- The default public scalars and their products are closed (D153). -/
instance : Tamarin.BPDrop := ⟨fun tr _ => .inr (Tamarin.bpDropAt_default rfl (fun _ => rfl) tr)⟩

#tamarin_proof_attacker_bp_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

/-! ## Messages -/

theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem ek_ne : ekUsage ≠ Usage.nothing := by simp [ekUsage, Usage.nothing]

/-- The usage of an honest scalar is exact: its label is secret. -/
theorem ephOk_usage {x : Bytes} {tr : ProofTrace} (h : ephOk x tr) : x.usage tr = ekUsage := by
  rcases h.2.2 with h' | h'
  · exact h'
  · rw [h.2.1] at h'; exact (secret_not_pub h').elim

theorem pub_view (hbd : BytesDisjoint) (s : String) : (pub s).view? AppF = none := hbd.app_lit _

theorem atom_of_view {x : Bytes} (h : x.view? AppF = none) : dhFactors x = [(x, 1)] := dhFactors_of_none h

/-- `pmult(x, 'P')` of an atom is the node. -/
theorem pmult_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pmult(x, pub "P") = node "pmult" [x, pub "P"] := by
  show app sig "pmult" [x, pub "P"] = _
  rw [app_pmult sig_dh sig_bp]
  exact mkPMult_atom (atom_of_view hx) (ne_one_of_view hx) (pub_view hbd "P")

/-- `pmult(x, 'P')` of an atom is publishable (D153). -/
theorem pmult_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hx : x.view? AppF = none) : (node "pmult" [x, pub "P"]).Publishable tr :=
  pmult_atom_publishable rfl (pub_publishable "P" tr) hxi (atom_of_view hx)

/-- The value of a session key `em(XB, XC)^x`. -/
theorem key_eq (XB XC x : Bytes) : em(XB, XC) ^ₜ x = mkExp (mkEm XB XC) x := by
  show app sig "exp" [app sig "em" [XB, XC], x] = _
  rw [app_exp sig_dh, app_em sig_dh sig_bp]

/-- **The key of three honest scalars is secret**: `em(pmult(b, 'P'), pmult(c, 'P'))^a` is
    `em('P', 'P')^(b*c*a)`, a pairing power of three secret atoms. -/
theorem honest_key (hbd : BytesDisjoint) {a b c : Bytes} {tr : ProofTrace}
    (ha : ephOk a tr) (hb : ephOk b tr) (hc : ephOk c tr) :
    (mkExp (mkEm (node "pmult" [b, pub "P"]) (node "pmult" [c, pub "P"])) a).label tr = Label.secret := by
  have hav := atom_of_view (view_of_usage (ephOk_usage ha) ek_ne)
  have hbv := atom_of_view (view_of_usage (ephOk_usage hb) ek_ne)
  have hcv := atom_of_view (view_of_usage (ephOk_usage hc) ek_ne)
  have hbc : mkMult [b, c] ≠ node "one" [] := mkMult_atoms_ne_one hcv hbv
  have hbca : mkMult [mkMult [b, c], a] ≠ node "one" [] := by
    apply ne_one_of_fw (a := a)
    rw [fw_mkMult2, fw_mkMult2, fw_atomic hav, fw_atomic hbv, fw_atomic hcv]
    split <;> split <;> simp
  rw [mkEm_same hbc, mkExp_exp (ne_one_of_view (view_of_usage (ephOk_usage ha) ek_ne)) hbca]
  exact exp_three_secret (fun _ => rfl) (fun e => by rw [fw_mkMult2, fw_mkMult2]) hbv hcv hav
    hb.2.1 hc.2.1 ha.2.1

/-- A corrupt long-term key: `LtkReveal` was logged. -/
theorem ltk_corrupt {l X : Bytes} {tr : ProofTrace} (hl : l.label tr = ltkLabel X)
    (h : (l.label tr).CanFlow Label.pub tr.erase) : (ltkLabel X).IsCorrupt tr.erase := by
  rw [← hl]; exact corrupt_of_canFlow h

/-- The point of a signed message of an uncorrupted party: `pmult(x, 'P')` for an honest `x`. -/
theorem signed_point {B U X l : Bytes} {tr : ProofTrace} (hll : l.label tr = ltkLabel B)
    (hlu : l.HasUsage (ltkUsage B) tr)
    (hsig : (node "sign" [⟪B, U, X⟫, l]).Publishable tr) :
    (∃ x, X = node "pmult" [x, pub "P"] ∧ ephOk x tr) ∨ (ltkLabel B).IsCorrupt tr.erase := by
  rcases sign_inv hsig with hp | hc
  · rcases hlu with hu | hu
    · rw [hu] at hp
      obtain ⟨U', x, he, hx⟩ := hp B rfl
      have := tuple_inj_of_free pair_free (by simp) he
      simp only [List.cons.injEq, and_true] at this
      exact .inl ⟨x, this.2.2, hx⟩
    · exact .inr (ltk_corrupt hll hu)
  · exact .inr (ltk_corrupt hll hc.2)

/-! The `let` of the original rule `Proto1`, which the printed rule writes out (`@[simp]`). -/

@[simp] def Proto1.hkA (σ : Proto1.Vars) (fr : Vector Bytes Proto1.nFresh) : Bytes :=
  pmult(Proto1.ekA fr, pub "P")

/-! ## Multiset unions -/

theorem app_union (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args

theorem union_arity : (sig.funs.filter (fun s => s.name == "add")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "add" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => (rhsSimpleN "add") r.rhs) = true := by decide

/-! ### Normal forms with Diffie-Hellman and bilinear pairing are good for `add` (as `normal_ugood_bp`) -/


/-- The atoms of a good value are good (they are below products and inverses). -/
theorem UGoodA_atoms : ∀ (b : Bytes), UGoodN "add" b → ∀ y ∈ dhAtoms b, UGoodN "add" y := by
  apply app_induction (fun b => UGoodN "add" b → ∀ y ∈ dhAtoms b, UGoodN "add" y)
  · intro b hv hb y hy
    rw [dhAtoms_of_none hv, List.mem_singleton] at hy
    subst hy; exact hb
  · intro v ih hb y hy
    have hn : BytesView.pack v = node v.sym v.args := rfl
    rw [hn] at hb hy
    rcases mem_dhAtoms_node hy with h | ⟨-, a, ha, hya⟩
    · rw [h]; exact hb
    · exact ih a ha (hb.args a ha) y hya

theorem UGoodA_one : UGoodN "add" (node "one" []) := .app "one" [] (by decide) (by simp)

theorem UGoodA_dhOfFactors {fs : List (Bytes × Int)} (h : ∀ p ∈ fs, UGoodN "add" p.1) : UGoodN "add" (Tamarin.dhOfFactors fs) :=
  dhOfFactors_ind (UGoodN "add") h UGoodA_one (fun xs hx => .app "mult" xs (by decide) hx)
    (fun x hx => .app "inv" [x] (by decide) (by simpa using hx))

theorem UGoodA_mkMult {args : List Bytes} (h : ∀ a ∈ args, UGoodN "add" a) : UGoodN "add" (Tamarin.mkMult args) := by
  unfold Tamarin.mkMult
  exact UGoodA_dhOfFactors fun p hp => by
    obtain ⟨a, ha, hpa, -⟩ := mem_collect_mult hp
    exact UGoodA_atoms a (h a ha) _ hpa

theorem UGoodA_mkInv {x : Bytes} (h : UGoodN "add" x) : UGoodN "add" (Tamarin.mkInv x) := by
  unfold Tamarin.mkInv
  exact UGoodA_dhOfFactors fun p hp => UGoodA_atoms x h _ (mem_collect_inv hp).1

theorem UGoodA_mkExp {x e : Bytes} (hx : UGoodN "add" x) (he : UGoodN "add" e) : UGoodN "add" (Tamarin.mkExp x e) := by
  rcases mkExp_cases x e with h | ⟨b, e0, rfl, h | h⟩ | h
  · rw [h]; exact hx
  · rw [h]; exact hx.args b (by simp)
  · rw [h]
    refine .app "exp" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx.args a (by simp)
    · exact UGoodA_mkMult fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hx.args c (by simp)
        · exact he
  · rw [h]
    refine .app "exp" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact he

theorem UGoodA_bpSplit {p : Bytes} (h : UGoodN "add" p) : UGoodN "add" (Tamarin.bpSplit p).1 ∧ UGoodN "add" (Tamarin.bpSplit p).2 := by
  unfold Tamarin.bpSplit
  split
  · next v hv =>
    split
    · next s q hs ha =>
      have hb := eq_node_of_view hv
      rw [hs, ha] at hb
      rw [hb] at h
      exact ⟨h.args s (by simp), h.args q (by simp)⟩
    · exact ⟨UGoodA_one, h⟩
  · exact ⟨UGoodA_one, h⟩

theorem UGoodA_mkPMult {s p : Bytes} (hs : UGoodN "add" s) (hp : UGoodN "add" p) : UGoodN "add" (Tamarin.mkPMult s p) := by
  have h := UGoodA_bpSplit hp
  unfold Tamarin.mkPMult
  rcases hsp : Tamarin.bpSplit p with ⟨t, q⟩
  rw [hsp] at h
  simp only
  have hst : UGoodN "add" (Tamarin.mkMult [s, t]) := UGoodA_mkMult fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hs
    · exact h.1
  split
  · exact h.2
  · refine .app "pmult" _ (by decide) fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hst
    · exact h.2

theorem UGoodA_mkEm {p q : Bytes} (hp : UGoodN "add" p) (hq : UGoodN "add" q) : UGoodN "add" (Tamarin.mkEm p q) := by
  have h1 := UGoodA_bpSplit hp
  have h2 := UGoodA_bpSplit hq
  unfold Tamarin.mkEm
  rcases e1 : Tamarin.bpSplit p with ⟨s, p0⟩
  rcases e2 : Tamarin.bpSplit q with ⟨t, q0⟩
  rw [e1] at h1
  rw [e2] at h2
  simp only
  apply UGoodA_mkExp
  · split
    · exact .app "em" _ (by decide) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h1.2
        · exact h2.2
    · exact .app "em" _ (by decide) fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact h2.2
        · exact h1.2
  · exact UGoodA_mkMult fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h1.1
      · exact h2.1

/-- **Normal forms are good** (`normal_ugood`) also with Diffie-Hellman and bilinear pairing: products,
    inverses, powers, points and pairings are built from (parts of) good values and are not unions. -/
theorem normal_ugood_bpA (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : UGoodN "add" b := by
  have hU := sig_union_arity
  have hrhs := rhs_simple
  have hxor := sig_xor
  induction h with
  | pub b hb => exact .atom b (view_none_of_pub hd hb)
  | fresh b hb => exact .atom b (view_none_of_fresh hd hb)
  | app f args hs _ ih =>
    by_cases hu : f = "add"
    · subst hu
      rw [app_union]
      have h2 := hU _ hs
      have hflat : ∀ y ∈ args.flatMap (unionArgsN "add"), UGoodN "add" y ∧ (unionArgsN "add") y = [y] := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        exact (ih a ha).unionArgs_elems y hya
      have hlen : 2 ≤ (args.flatMap (unionArgsN "add")).length := by
        refine Nat.le_trans h2 (length_flatMap_ge fun a ha => ?_)
        rcases (ih a ha).unionArgs_cases with he | ⟨hl, -⟩
        · rw [he]; simp
        · omega
      unfold mkUnionN
      split
      · next x hx =>
        have := congrArg List.length hx
        rw [List.length_mergeSort, List.length_singleton] at this
        omega
      · next xs hxs =>
        refine .union _ (by rw [List.length_mergeSort]; exact hlen) (fun a ha => ?_) (fun a ha => ?_)
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).1
        · exact (hflat a ((List.mergeSort_perm _ _).subset ha)).2
    · unfold Tamarin.app
      have hu' : (sig.multiset && decide (f = "union")) = false := by simp [sig_multiset]
      simp only [hu', Bool.false_eq_true, ↓reduceIte]
      by_cases hdh : (sig.dh && Semantics.Signature.dhSyms.contains f) = true
      · simp only [hdh, ↓reduceIte]
        unfold dhApp
        split
        · exact UGoodA_mkMult ih
        · exact UGoodA_mkInv (ih _ (by simp))
        · exact UGoodA_mkExp (ih _ (by simp)) (ih _ (by simp))
        · exact .app _ _ hu ih
      simp only [hdh, Bool.false_eq_true, ↓reduceIte]
      by_cases hbp : (sig.dh && sig.bp && Semantics.Signature.bpSyms.contains f) = true
      · simp only [hbp, ↓reduceIte]
        unfold bpApp
        split
        · exact UGoodA_mkPMult (ih _ (by simp)) (ih _ (by simp))
        · exact UGoodA_mkEm (ih _ (by simp)) (ih _ (by simp))
        · exact .app _ _ hu ih
      simp only [hbp, Bool.false_eq_true, ↓reduceIte, hxor, Bool.false_and]
      cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
      | none => rw [acSym?_ne sig_ac hu]; exact .app f args hu ih
      | some b0 =>
        simp only
        obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
        have hsimple : (rhsSimpleN "add") r.rhs = true := List.all_eq_true.1 hrhs r hr
        unfold Semantics.RRule.rewrite? at hrw
        split at hrw
        · next g ps hlhs =>
          split at hrw
          · obtain ⟨sb, hm, rfl⟩ := Option.map_eq_some_iff.1 hrw
            have hgood := matchEquationTerms_goodN_aux ps (fun p _ => matchEquationTerm_goodN p) args ih hm (by simp)
            unfold rhsSimpleN at hsimple
            split at hsimple
            · next n hrhs' =>
              rw [hrhs']
              simp only [instEquationTerm]
              cases hl : sb.lookup n with
              | none => exact .app "⊥" [] (by decide) (by simp)
              | some v => exact hgood (n, v) (lookup_mem hl)
            · next g' hrhs' =>
              rw [hrhs']
              simp only [instEquationTerm, instEquationTerms]
              exact .app g' [] (by simpa using hsimple) (by simp)
            · cases hsimple
          · cases hrw
        · cases hrw


/-- `B + C = B0 + C0` for normal forms `B`, `C` and public names `B0`, `C0`: the same elements. -/
theorem union2 (hbd : BytesDisjoint) {B C B0 C0 : Bytes} (hB : IsNormal sig B) (hC : IsNormal sig C)
    (hB0 : isPub B0 = true) (hC0 : isPub C0 = true) (h : add(B, C) = add(B0, C0)) :
    (B = B0 ∧ C = C0) ∨ (B = C0 ∧ C = B0) := by
  have hg : ∀ {b}, IsNormal sig b → UGoodN "add" b :=
    normal_ugood_bpA hbd
  have h' : app sig "add" [B, C] = app sig "add" [B0, C0] := h
  rw [app_union, app_union] at h'
  exact union2_eqN (hg hB) (hg hC) (unionArgsN_of_none (view_none_of_pub hbd hB0))
    (unionArgsN_of_none (view_none_of_pub hbd hC0)) h'

/-! ## The rules keep the invariant -/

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
    · exact ⟨fr[0], ep _, h0⟩
  · intro m hm
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkReveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem proto1_ok (hbd : BytesDisjoint) : RuleInv Proto1 (fun _ _ => (fun _ => Label.secret, ekUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hA, -, hB, hC⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Proto1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Proto1], ?_⟩
  intro tr' hle _ _
  obtain ⟨hli, -, hlu⟩ := lift3 hle hp
  obtain ⟨hxi, hxl, hxu⟩ := lift3 hle (hfr 0 (by decide))
  have hxl' : fr[0].label tr' = Label.secret := hxl
  have hx : ephOk fr[0] tr' := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl', hxu⟩
  have hxv := view_of_usage (ephOk_usage hx) ek_ne
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Proto1, List.mem_singleton] at hc
    subst hc
    exact ⟨hxi, hxl', hxu⟩
  intro o ho
  simp only [Proto1, List.mem_singleton] at ho
  subst ho
  have hX : Proto1.hkA σ fr = node "pmult" [fr[0], pub "P"] := pmult_eq hbd hxv
  have hX' := hX
  simp only [Proto1.hkA] at hX'
  first | rw [hX] | rw [hX']
  have hXp := pmult_publishable hbd hxi hxv
  have hAp := isPub_publishable hA tr'
  have hUp : (add(σ.B, σ.C)).Publishable tr' := by
    show (app sig "add" [σ.B, σ.C]).Publishable tr'
    rw [app_union]
    exact mkUnionN_publishable (by decide) (by decide) (by decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨isPub_publishable hB tr', isPub_publishable hC tr'⟩)
  have hm : ⟪σ.A, add(σ.B, σ.C), node "pmult" [fr[0], pub "P"]⟫.Invariant tr' :=
    tuple_InvariantAC sig_knownAC rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hAp.1, hUp.1, hXp.1⟩)
  rw [es]
  refine tuple_publishableAC sig_knownAC rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hXp, sign_publishable hm hli ?_⟩
  rcases hlu with hu | hu
  · left
    rw [hu]
    intro A hA'
    obtain rfl := ltkUsage_inj hA'
    exact ⟨add(σ.B, σ.C), fr[0], rfl, hx⟩
  · exact .inr ⟨hli, hu⟩⟩

theorem proto2_ok (hbd : BytesDisjoint) : RuleInv Proto2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hB, hC, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.PState σ.A add(σ.B, σ.C) σ.ekA))) (by simp [Proto2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hai, hal, hau⟩ := h1
  have ha : ephOk σ.ekA tr := ⟨Bytes.wellFormed_of_invariant _ _ hai, hal, hau⟩
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B pk(σ.ltkB)))) (by simp [Proto2])
  simp only [Prem.fact, stateInv_user, ep] at h2
  obtain ⟨lb, hpkb, -, hlbl, hlbu⟩ := h2
  have hlb : σ.ltkB = lb := by have := (node_inj hpkb).2; simpa using this
  subst hlb
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.C pk(σ.ltkC)))) (by simp [Proto2])
  simp only [Prem.fact, stateInv_user, ep] at h3
  obtain ⟨lc, hpkc, -, hlcl, hlcu⟩ := h3
  have hlc : σ.ltkC = lc := by have := (node_inj hpkc).2; simpa using this
  subst hlc
  have h4 := hprems (Prem.linear (LFact.In ⟪σ.XB, sign(⟪σ.B, add(σ.A, σ.C), σ.XB⟫, σ.ltkB)⟫)) (by simp [Proto2])
  simp only [Prem.fact, stateInv_In, es] at h4
  have h5 := hprems (Prem.linear (LFact.In ⟪σ.XC, sign(⟪σ.C, add(σ.A, σ.B), σ.XC⟫, σ.ltkC)⟫)) (by simp [Proto2])
  simp only [Prem.fact, stateInv_In, es] at h5
  have hargs4 := tuple_args_publishableAC sig_knownAC rfl h4 (by simp)
  have hargs5 := tuple_args_publishableAC sig_knownAC rfl h5 (by simp)
  have hXB := hargs4 σ.XB (by simp)
  have hXC := hargs5 σ.XC (by simp)
  have hsB := signed_point (U := add(σ.A, σ.C)) (X := σ.XB) hlbl hlbu (hargs4 _ (by simp))
  have hsC := signed_point (U := add(σ.A, σ.B)) (X := σ.XC) hlcl hlcu (hargs5 _ (by simp))
  have hki : (em(σ.XB, σ.XC) ^ₜ σ.ekA).Invariant tr := by
    rw [key_eq]; exact mkExp_Invariant (mkEm_Invariant hXB.1 hXC.1) hai
  have key : keyInv add(σ.B, σ.C) (em(σ.XB, σ.XC) ^ₜ σ.ekA) tr := by
    refine ⟨hki, ?_⟩
    rcases hsB with ⟨xb, hxbe, hxb⟩ | hcb
    · rcases hsC with ⟨xc, hxce, hxc⟩ | hcc
      · left; rw [key_eq, hxbe, hxce]; exact honest_key hbd ha hxb hxc
      · exact .inr ⟨σ.B, σ.C, rfl, hB, hC, .inr hcc⟩
    · exact .inr ⟨σ.B, σ.C, rfl, hB, hC, .inl hcb⟩
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Proto2], by simp [Proto2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha'
  simp only [Proto2, List.mem_singleton] at ha'
  subst ha'
  exact key⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, proto1_ok hbd⟩
  · exact ⟨_, proto2_ok hbd⟩

/-! ## The lemma -/

/-- **`Session_Key_Secrecy_PFS`**, proven with Bob DyLean's methodology: the invariant of
    `SessionKey(A, B + C, k)` gives a secret `k`, which `K(k)` would make publishable, or a
    long-term key of `B` or `C` revealed before the session key. -/
theorem Session_Key_Secrecy_PFS_proof : Session_Key_Secrecy_PFS := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ A B hB C hC k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : keyInv add(B, C) k (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hki, hk⟩ := hev
  rcases hk with hs | ⟨B0, C0, hU, hB0, hC0, hr⟩
  · exact (not_K_of_secret hinv hki hs hj).elim
  · have reveal : ∀ X, (ltkLabel X).IsCorrupt (trP.prefix i).erase →
        ∃ l, ActionAt trP.erase l (LAction.user (Action.LtkReveal X)) ∧ l < i := by
      intro X ⟨r, hr⟩
      rw [Trace.erase_prefix] at hr
      obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
      exact ⟨r, hr', hlt⟩
    -- the printed conclusion nests its disjunctions to the left
    rcases union2 hbd hB hC hB0 hC0 hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hr with hr | hr
      · exact .inl (.inr (reveal _ hr))
      · exact .inr (reveal _ hr)
    · rcases hr with hr | hr
      · exact .inr (reveal _ hr)
      · exact .inl (.inr (reveal _ hr))

end Joux
