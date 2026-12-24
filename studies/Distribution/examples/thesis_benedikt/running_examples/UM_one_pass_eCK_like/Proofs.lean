/-
  Design document §16 (D70): the lemma `UM_secure_responder` of
  `examples/thesis-benedikt/running-examples/UM_one_pass_eCK_like.spthy` (the one-pass Unified Model),
  proven with Bob DyLean's methodology, without hypotheses.

  The labels: a long-term key of `A` is corrupt once `RevealLtk(A)` is logged; the ephemeral key `x`
  of an initiator session `<A, B, g^x, 'I'>` once `RevealEphk` of that session is. The responder's
  key is `h(<X^eb, (g^ea)^eb, A, B, X>)`; a known hash has a corrupt argument, a tuple corrupt
  components. So `(g^ea)^eb` is corrupt: `ea` or `eb` is (`RevealLtk(A)` or `RevealLtk(B)`); and
  `X^eb` is corrupt: with a matching initiator session, `X = g^x` for its ephemeral `x`, so `x` or
  `eb` is corrupt, and `x` is corrupt only once the matching session's ephemeral was revealed.
-/
import Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_eCK_like.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace UM_one_pass_eCK_like

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Labels and invariants -/

/-- `g^z`. -/
abbrev gx (z : Bytes) : Bytes := pub "g" ^ₜ z

/-- The label of `A`'s long-term keys: corrupt once `RevealLtk(A)` is logged. -/
def revLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ k, ActionAt tr k (LAction.user (Action.RevealLtk A))
  isCorrupt_mono _ _ hle := fun ⟨k, h⟩ => ⟨k, actionAt_later hle h⟩

/-- The label of the ephemeral key `x` of the initiator session `<A, B, g^x, 'I'>`. -/
def ephLabel (A B x : Bytes) : Label where
  IsCorrupt tr := ∃ k, ActionAt tr k (LAction.user (Action.RevealEphk ⟪A, B, gx x, pub "I"⟫))
  isCorrupt_mono _ _ hle := fun ⟨k, h⟩ => ⟨k, actionAt_later hle h⟩

/-- A key with the label `L`. -/
def keyOf (L : Label) (x : Bytes) (tr : ProofTrace) : Prop := x.Invariant tr ∧ x.label tr = L

theorem keyOf_later {L : Label} {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keyOf L x tr1) :
    keyOf L x tr2 :=
  ⟨Bytes.Invariant.mono_fast _ tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono x tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => keyOf (revLabel A) l tr
    | .Pk A p => ∀ e, isFresh e = true → p = gx e → keyOf (revLabel A) e tr
    | .Ephk sid x => ∃ A B, sid = ⟪A, B, gx x, pub "I"⟫ ∧ keyOf (ephLabel A B x) x tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact keyOf_later hle h
    | Pk A p => exact fun e he hp => keyOf_later hle (h e he hp)
    | Ephk sid x => obtain ⟨A, B, hs, hk⟩ := h; exact ⟨A, B, hs, keyOf_later hle hk⟩

/-- A responder's key and an initiator's ephemeral key. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Accept sid k =>
      (∀ B A X, sid = ⟪B, A, X, pub "R"⟫ → ∃ ea eb, isFresh ea = true ∧ isFresh eb = true ∧
        keyOf (revLabel A) ea tr ∧ keyOf (revLabel B) eb tr ∧
        k = h(⟪X ^ₜ eb, gx ea ^ₜ eb, A, B, X⟫)) ∧
      (∀ A B X, sid = ⟪A, B, X, pub "I"⟫ → ∃ x, isFresh x = true ∧ X = gx x ∧ keyOf (ephLabel A B x) x tr)
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Diffie-Hellman (as in `NAXOSeCKProofs`) -/

theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)

def DA (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem da_fresh {x : Bytes} (h : isFresh x = true) : DA x :=
  ⟨dhFactors_of_none (view_of_fresh bytes_disjoint h), ne_one_of_view (view_of_fresh bytes_disjoint h)⟩

theorem gxe {z : Bytes} (h : DA z) : gx z = node "exp" [pub "g", z] := by
  rw [gx, ex]; exact mkExp_atom (bytes_disjoint.app_lit _) h.2

theorem gx_inj {a b : Bytes} (ha : DA a) (hb : DA b) (h : gx a = gx b) : a = b := by
  rw [gxe ha, gxe hb] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

theorem fw2 {p q : Bytes} (hp : DA p) (hq : DA q) (z : Bytes) :
    fw (dhFactors (mkMult [p, q])) z = (if p = z then 1 else 0) + (if q = z then 1 else 0) := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hp.1,
    fw_atomic hq.1]

theorem mult_ne_one {p q : Bytes} (hp : DA p) (hq : DA q) : mkMult [p, q] ≠ node "one" [] :=
  ne_one_of_fw (a := p) (by rw [fw2 hp hq]; by_cases e : q = p <;> simp [e])

theorem dhe {a b : Bytes} (ha : DA a) (hb : DA b) :
    gx a ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  rw [gxe ha, ex, mkExp_exp hb.2 (mult_ne_one ha hb)]

/-- A corrupt `(g^y)^x`: one of the two exponents is corrupt. -/
theorem dh_corrupt {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace} (hx : DA x) (hy : DA y)
    (h : ((gx y ^ₜ x).label tr).IsCorrupt trL) : (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhe hy hx] at h
  exact exp_mult_corrupt hx.1 hy.1 h

theorem gx_publishable {z : Bytes} {tr : ProofTrace} (hz : DA z) (hzi : z.Invariant tr) : (gx z).Publishable tr := by
  rw [gxe hz]
  exact exp_atom_publishable (pub_publishable "g" tr) hzi hz.1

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

theorem tag_ne {a b c a' b' c' : Bytes} (h : ⟪a, b, c, pub "I"⟫ = ⟪a', b', c', pub "R"⟫) : False := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact pub_ne (by decide) this.2.2.2

theorem tuple4_inj' {a b c d a' b' c' d' : Bytes} (h : ⟪a, b, c, d⟫ = ⟪a', b', c', d'⟫) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-! ## The rules keep the invariant -/

theorem generate_ok : RuleInvF Generate_key (fun σ _ => (fun _ => revLabel σ.A, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, Generate_key, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hf0 := (hfresh 0 (by decide)).1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Generate_key, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h0.1, h0.2.1⟩
    · intro e he hp
      obtain rfl := gx_inj (da_fresh he) (da_fresh hf0) hp.symm
      exact ⟨h0.1, h0.2.1⟩
  · intro o ho
    simp only [Generate_key, List.mem_singleton] at ho
    subst ho
    exact gx_publishable (da_fresh hf0) h0.1⟩

theorem initiator_ok : RuleInvF Initiator (fun σ _ => (fun v => ephLabel σ.A σ.B v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  have h0 := hfr 0 (by decide)
  have hf0 := (hfresh 0 (by decide)).1
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Initiator, List.mem_singleton] at ha
    subst ha
    refine ⟨fun B A X hx => (tag_ne hx).elim, fun A B X hx => ?_⟩
    obtain ⟨rfl, rfl, rfl, -⟩ := tuple4_inj' hx
    exact ⟨fr[0], hf0, rfl, h0.1, h0.2.1⟩
  have h0' := lift3 hle h0
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Initiator, List.mem_singleton] at hc
    subst hc
    exact ⟨σ.A, σ.B, rfl, h0'.1, h0'.2.1⟩
  · intro o ho
    simp only [Initiator, List.mem_singleton] at ho
    subst ho
    exact gx_publishable (da_fresh hf0) h0'.1⟩

theorem responder_ok : RuleInvF Responder (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.B σ.eb))) (by simp [Responder])
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A (pub "g" ^ₜ (σ.ea))))) (by simp [Responder])
  simp only [Prem.fact, stateInv_user] at h2 h3
  have h2 : keyOf (revLabel σ.B) σ.eb tr := h2
  have h3 : keyOf (revLabel σ.A) σ.ea tr := h3 σ.ea hwf.2.2.2.2 rfl
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Responder], by simp [Responder]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Responder, List.mem_singleton] at ha
  subst ha
  refine ⟨fun B A X hx => ?_, fun A B X hx => (tag_ne hx.symm).elim⟩
  obtain ⟨rfl, rfl, rfl, -⟩ := tuple4_inj' hx
  exact ⟨σ.ea, σ.eb, hwf.2.2.2.2, hwf.2.2.1, h3, h2, rfl⟩⟩

theorem ephReveal_ok : RuleInvF Ephemeral_Reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.sid σ.x))) (by simp [Ephemeral_Reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨A, B, hsid, hk⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Ephemeral_Reveal, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Ephemeral_Reveal], ?_⟩⟩
  have hk' := keyOf_later hle hk
  intro o ho
  simp only [Ephemeral_Reveal, List.mem_singleton] at ho
  subst ho
  refine ⟨hk'.1, ?_⟩
  rw [hk'.2]
  have hr : ActionAt tr'.erase tr.length (LAction.user (Action.RevealEphk σ.sid)) :=
    actionAt_of_loggedAt hlog (by simp [Ephemeral_Reveal])
  rw [hsid] at hr
  exact fun trL hL _ => ⟨tr.length, actionAt_later hL hr⟩⟩

theorem ltkReveal_ok : RuleInvF Ltk_Reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Ltk_Reveal])
  simp only [Prem.fact, stateInv_user] at h
  have h : keyOf (revLabel σ.A) σ.ea tr := h
  refine ⟨by simp [eventInv_mkInstance, Ltk_Reveal, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Ltk_Reveal], ?_⟩⟩
  have hk' := keyOf_later hle h
  intro o ho
  simp only [Ltk_Reveal, List.mem_singleton] at ho
  subst ho
  refine ⟨hk'.1, ?_⟩
  rw [hk'.2]
  have hr : ActionAt tr'.erase tr.length (LAction.user (Action.RevealLtk σ.A)) :=
    actionAt_of_loggedAt hlog (by simp [Ltk_Reveal])
  exact fun trL hL _ => ⟨tr.length, actionAt_later hL hr⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, generate_ok⟩
  · exact ⟨_, initiator_ok⟩
  · exact ⟨_, responder_ok⟩
  · exact ⟨_, ephReveal_ok⟩
  · exact ⟨_, ltkReveal_ok⟩

/-! ## The lemma -/

/-- A key of the label `L` on a prefix: its label on the trace is `L`. -/
theorem keyOf_trP {L : Label} {x : Bytes} {trP : ProofTrace} {i : Nat} (h : keyOf L x (trP.prefix i)) :
    x.label trP = L := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2

/-- **`UM_secure_responder`**, proven with Bob DyLean's methodology: a known responder key has a
    corrupt `(g^ea)^eb` (a revealed long-term key) and a corrupt `X^eb`, which with a matching
    session `X = g^x` needs `x`, revealed only by `RevealEphk` of the matching session. -/
theorem UM_secure_responder_proof : UM_secure_responder := by
  rintro tr h _ _ i j A B X key msid ⟨hi, hj, rfl⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨_, _, _, hR, -⟩ := act_inv hinv hi
  obtain ⟨ea, eb, hea, heb, hka, hkb, rfl⟩ := hR B A X rfl
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), eh] at hkc
  have ht := h_corrupt hkc
  have hX := tuple_corrupt sig_known rfl ht (X ^ₜ eb) (by simp)
  have hAB := tuple_corrupt sig_known rfl ht (gx ea ^ₜ eb) (by simp)
  have hla := keyOf_trP hka
  have hlb := keyOf_trP hkb
  rcases dh_corrupt (da_fresh heb) (da_fresh hea) hAB with hb | ha
  · rw [hlb] at hb
    exact .inl hb
  · rw [hla] at ha
    by_cases hrb : ∃ k, ActionAt trP.erase k (LAction.user (Action.RevealLtk B))
    · exact .inl hrb
    by_cases hm : ∃ k key_, ActionAt trP.erase k (LAction.user (Action.Accept ⟪A, B, X, pub "I"⟫ key_))
    · obtain ⟨k, key_, hk⟩ := hm
      obtain ⟨_, _, _, -, hI⟩ := act_inv hinv hk
      obtain ⟨x, hx, rfl, hkx⟩ := hI A B X rfl
      rcases dh_corrupt (da_fresh heb) (da_fresh hx) hX with hb | hxc
      · rw [hlb] at hb
        exact (hrb hb).elim
      · rw [keyOf_trP hkx] at hxc
        obtain ⟨k', hk'⟩ := hxc
        exact .inr (.inl ⟨k', _, hk', ha.choose_spec⟩)
    · exact .inr (.inr ⟨hm, ha⟩)

end UM_one_pass_eCK_like
