/-
  Proof: the secrecy lemma `secret_A` of `manual/code/secrecy-asymm.spthy` (the Tamarin
  manual's example of secrecy with asymmetric encryption). `A` sends a fresh `na` to `B`,
  encrypted under a public key that `B` registered: `aenc(<A, na>, pk(ltkB))`. Unless a
  long-term key of `A` or `B` is revealed, the attacker never knows `na`. (The manual's
  `secret_B` is false: `B` cannot tell who sent the message.)

  The proof uses the safety invariant (`TamarinDyLean/ProtocolProofs/Secrecy.lean`) with the secrets `na`
  and every long-term key that `B` registered. It assumes that DyLean's trace entries and
  values are disjoint (`TraceDisjoint`, `BytesDisjoint`) and that the attacker is the one
  the DSL builds (`AttackerExact`).

  Superseded under D70 (design document §10): this proof assumes `AttackerExact` (§17, item 3);
  `SecrecyAsymmDyLeanProofs.lean` proves the lemma with Bob DyLean's methodology, without hypotheses. Kept as
  an example of the safety invariant (§14).
-/
import Distribution.manual.code.secrecy_asymm.Theory
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace secrecy_asym_enc.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open secrecy_asym_enc

/-- The signature has only the equations of pairs and asymmetric encryption. -/
theorem sig_builtin : BuiltinOnly sig := .merge (.merge .pairing .asymmetricEncryption) (.of_nil rfl)

section Facts

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `Ltk(X, l)` is stored by a step of `Register_pk` for `X`, right after its event; `l` is
    its fresh value. -/
theorem ltk_from {h : Nat} {x l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l)))) :
    ∃ pre σ hs, StepAt rules es pre Register_pk σ hs ∧ σ.X = x ∧
      l = freshValue (pre.length + 0) 32 ∧ h = pre.length + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Ltk.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, by (rw [← hf.2]; try dsimp only [Register_pk.ltkX]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
    | 1, _ => simp at hf
  · simp [Reveal_ltk] at hc
  · simp only [A_1_send, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
  · simp only [B_1_receive, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf

/-- A long-term key belongs to one name. -/
theorem ltk_unique {h h' : Nat} {x x' l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l))))
    (hh' : es[h']? = some (.st (.user (Fact.Ltk x' l)))) : x = x' := by
  obtain ⟨pre, σ, hs, hR, rfl, hl, rfl⟩ := ltk_from hes hh
  obtain ⟨pre', σ', hs', hR', rfl, hl', rfl⟩ := ltk_from hes hh'
  have hp := (hR.fresh_unique rule_names_nodup hR' (by decide) (by decide) (hl.symm.trans hl')).1
  rw [hp, hh'] at hh
  simpa using hh.symm

/-- `Pk(X, p)` is stored by a step of `Register_pk` for `X`: `p = pk(l)` for a long-term key
    `l` of `X`. -/
theorem pk_from {h : Nat} {x p : Bytes} (hh : es[h]? = some (.st (.user (Fact.Pk x p)))) :
    ∃ (l : Bytes) (h' : Nat), p = pk(l) ∧ es[h']? = some (.st (.user (Fact.Ltk x l))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Pk.injEq] at hf
      refine ⟨_, pre.length + Register_pk.nFresh + 1 + 0, hf.2.symm, ?_⟩
      have := hstep.conc 0 (by simp [Register_pk])
      simpa [Register_pk, hf.1] using this
  · simp [Reveal_ltk] at hc
  · simp only [A_1_send, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
  · simp only [B_1_receive, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf

end Facts

/-- `secret_A`, proven. The event at `i` is a step `T` of `A_1_send`, and `n` is its fresh
    value `na`. If no long-term key of `B` is revealed, the secrets `na` and `B`'s long-term
    keys stay safe: `Register_pk` sends public keys; `Reveal_ltk` sends the keys of other
    names; `T` sends `aenc(<A, na>, pk(l))` with `l` a key of `B`; the other steps of
    `A_1_send` send other fresh values; `B_1_receive` sends nothing; and the attacker's
    random values are other values. -/
theorem secret_a (ha : AttackerExact sig) :
    secret_A := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  have hb : BytesDisjoint := bytes_disjoint
  intro tr hr _ _ n i ⟨hsec, hrole⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hrole
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i _).1 hsec
  obtain rfl : ri' = ri := by rw [hri] at hri'; simpa using hri'.symm
  obtain ⟨pre, r, σ, hs, hT, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hT.mem with rfl | rfl | rfl | rfl
  · simp [Register_pk] at hact
  · simp [Reveal_ltk] at hact
  · -- the step `T` of `A_1_send`, with fresh value `n`
    have hn : n = freshValue (pre.length + 0) 32 := by
      simp only [Rule.instAt, mkInstance, A_1_send, List.map_cons, List.map_nil, List.mem_cons,
        LAction.user.injEq, List.not_mem_nil, or_false] at hmem'
      rcases hmem' with h | h | h | h | h <;> simp at h
      (rw [h]; try dsimp only [A_1_send.na]; rw [freshVec_get _ _ 0 (by decide)])
    by_cases hrev : ∃ j, ActionAt (build es) j (.user (Action.Reveal σ.B))
    · -- a key of `B` is revealed
      obtain ⟨j, hj⟩ := hrev
      exact .inr ⟨σ.B, j, hj, (actionAt_build hd es _ _).2 ⟨_, hri, by simp [Rule.instAt, mkInstance, A_1_send]⟩⟩
    refine .inl fun ⟨j, hj⟩ => ?_
    -- the secrets: `na` and `B`'s long-term keys
    let Sec : Bytes → Prop := fun b =>
      b = freshValue (pre.length + 0) 32 ∨ ∃ h : Nat, es[h]? = some (.st (.user (Fact.Ltk σ.B b)))
    have hSec : ∀ b, Sec b → FreshAt rules es b := by
      rintro b (rfl | ⟨h, hh⟩)
      · exact hT.freshAt (by decide)
      · obtain ⟨pre', σ', hs', hR, -, rfl, -⟩ := ltk_from hes hh
        exact hR.freshAt (by decide)
    have hSec' : ∀ b, Sec b → ∃ t s, b = freshValue t s := fun b h => (hSec b h).exists
    -- the fresh value of a step of `Register_pk` is not `na`
    have reg_ne : ∀ {pre' : List (Entry Fact Action)} {σ' : Register_pk.Vars} {hs' : List Nat},
        StepAt rules es pre' Register_pk σ' hs' →
        freshValue (pre'.length + 0) 32 ≠ freshValue (pre.length + 0) 32 := by
      intro pre' σ' hs' hR he
      have := congrArg Tamarin.Rule.name (hR.fresh_unique rule_names_nodup hT (by decide) (by decide) he).2.1
      simp [Register_pk, A_1_send] at this
    refine not_K_of_safe (Prot := fun _ => True) hd ha hb sig_builtin rfl hes hSec (fun k m _ hk => ?_) hj (.inl hn)
    rcases net_origin hes hk with ⟨pre', s, hpfx, rfl, rfl⟩ | ⟨pre', r', σ', hs', o, ho, hstep, ho', rfl⟩
    · exact Safe.rand hb hSec hpfx
    · rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl
      · -- `Register_pk` sends a public key
        simp only [Register_pk, List.length_cons, List.length_nil] at ho ho'
        obtain rfl : o = 0 := by omega
        simp only [List.getElem_cons_zero] at ho'
        subst ho'
        exact Safe.app_hidden sig_builtin rfl (.inr (.inl rfl)) _
      · -- `Reveal_ltk` sends a long-term key, not one of `B`
        simp only [Reveal_ltk, List.length_cons, List.length_nil] at ho ho'
        obtain rfl : o = 0 := by omega
        simp only [List.getElem_cons_zero] at ho'
        subst ho'
        have hl : hs'.length = 1 := by have := hstep.checks.1; simpa [Reveal_ltk] using this
        match hs', hl with
        | [h1], _ =>
          obtain ⟨-, hlt⟩ := hstep.prem (Prem.persistent (.user (Fact.Ltk σ'.X σ'.ltkX)), h1) (by simp [Reveal_ltk])
          obtain ⟨pre'', σ'', hs'', hR, -, hl', -⟩ := ltk_from hes hlt
          rw [hl']
          refine .atom _ (hb.app_rnd _ _) ?_
          rintro (he | ⟨h, hh⟩)
          · exact reg_ne hR he
          · rw [← hl'] at hh
            have hx := ltk_unique hes hlt hh
            refine hrev ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep.event, ?_⟩⟩
            simp [Rule.instAt, mkInstance, Reveal_ltk, hx]
      · -- `A_1_send` sends `aenc(<A', na'>, pk(l))`
        simp only [A_1_send, List.length_cons, List.length_nil] at ho ho'
        obtain rfl : o = 0 := by omega
        simp only [List.getElem_cons_zero] at ho'
        subst ho'
        have hl : hs'.length = 2 := by have := hstep.checks.1; simpa [A_1_send] using this
        match hs', hl with
        | [h1, h2], _ =>
          obtain ⟨-, hpk⟩ := hstep.prem (Prem.persistent (.user (Fact.Pk σ'.B σ'.pkB)), h2) (by simp [A_1_send])
          obtain ⟨l, h', hpkB, hlt⟩ := pk_from hes hpk
          rw [app_node sig_builtin rfl (by decide), tuple_two sig_builtin rfl, hpkB,
            app_node sig_builtin rfl (by decide), A_1_send.na, freshVec_get _ _ 0 (by decide)]
          by_cases hp : pre'.length = pre.length
          · -- `T` itself: encrypted for `B`
            have hB : σ'.B = σ.B := by
              have := hstep.conc_eq hT hp 0 (by simp [A_1_send]) (by simp [A_1_send])
              simp only [A_1_send, List.getElem_cons_zero, Fact.St_A_1.injEq] at this
              exact this.2.2.2.1
            rw [hB] at hlt
            exact .aenc _ _ (.inr ⟨_, hlt⟩) trivial
          · -- another step: its fresh value is not secret
            refine .app _ _ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro a (rfl | rfl)
            · refine .app _ _ ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro a (rfl | rfl)
              · exact Safe.pub hb hSec' hstep.wf.1
              · refine .atom _ (hb.app_rnd _ _) ?_
                rintro (he | ⟨h, hh⟩)
                · exact hp (hstep.fresh_unique rule_names_nodup hT (by decide) (by decide) he).1
                · obtain ⟨pre'', σ'', hs'', hR, -, hl', -⟩ := ltk_from hes hh
                  have := congrArg Tamarin.Rule.name
                    (hstep.fresh_unique rule_names_nodup hR (by decide) (by decide) hl').2.1
                  simp [A_1_send, Register_pk] at this
            · exact .hidden _ _ (.inr (.inl rfl))
      · -- `B_1_receive` sends nothing
        simp [B_1_receive] at ho
  · -- `B_1_receive` logs `Role('B')`, not `Role('A')`
    simp only [B_1_receive, List.mem_cons, Action.Role.injEq, List.not_mem_nil, or_false] at hact
    rcases hact with h | h | h | h | h <;> try simp at h
    exact absurd (pub_inj h) (by decide)

end secrecy_asym_enc.Proofs
