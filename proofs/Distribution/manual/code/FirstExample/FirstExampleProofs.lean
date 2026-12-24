/-
  Proof: the secrecy lemma `Client_session_key_secrecy` of `manual/code/FirstExample.spthy`
  (the Tamarin manual's first example). A client sends a fresh session key `k` to a server
  `S`, encrypted under a public key that `S` registered: `aenc(k, pkS)`. The server answers
  with `h(k)`. Unless a long-term key of `S` is revealed, the attacker never knows `k`.

  The proof uses the safety invariant (`TamarinDyLean/ProtocolProofs/Secrecy.lean`) with the secrets `k`
  and every long-term key that `S` registered. It assumes that DyLean's trace entries and
  values are disjoint (`TraceDisjoint`, `BytesDisjoint`) and that the attacker is the one
  the DSL builds (`AttackerExact`).

  Superseded under D70 (design document §10): this proof assumes `AttackerExact` (§17, item 3);
  `FirstExampleDyLeanProofs.lean` proves the lemma with Bob DyLean's methodology, without hypotheses. Kept as
  an example of the safety invariant (§14).
-/
import Distribution.manual.code.FirstExample.Theory
import TamarinDyLean.ProtocolProofs.Secrecy

open DY Tamarin
open Tamarin.Notation

namespace FirstExample.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open FirstExample

/-- The signature has only the equations of pairs, hashing and asymmetric encryption. -/
theorem sig_builtin : BuiltinOnly sig :=
  .merge (.merge (.merge .pairing .hashing) .asymmetricEncryption) (.of_nil rfl)

section Facts

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `Ltk(A, l)` is stored by a step of `Register_pk` for `A`, right after its event; `l` is
    its fresh value. -/
theorem ltk_from {h : Nat} {x l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l)))) :
    ∃ pre σ hs, StepAt rules es pre Register_pk σ hs ∧ σ.A = x ∧
      l = freshValue (pre.length + 0) 32 ∧ h = pre.length + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Ltk.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, by (rw [← hf.2]; try dsimp only [Register_pk.ltk]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
    | 1, _ => simp at hf
  · simp [Get_pk] at hc
  · simp [Reveal_ltk] at hc
  · simp only [Client_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
  · simp [Client_2] at hc
  · simp [Serv_1] at hc

/-- A long-term key belongs to one name. -/
theorem ltk_unique {h h' : Nat} {x x' l : Bytes} (hh : es[h]? = some (.st (.user (Fact.Ltk x l))))
    (hh' : es[h']? = some (.st (.user (Fact.Ltk x' l)))) : x = x' := by
  obtain ⟨pre, σ, hs, hR, rfl, hl, rfl⟩ := ltk_from hes hh
  obtain ⟨pre', σ', hs', hR', rfl, hl', rfl⟩ := ltk_from hes hh'
  have hp := (hR.fresh_unique rule_names_nodup hR' (by decide) (by decide) (hl.symm.trans hl')).1
  rw [hp, hh'] at hh
  simpa using hh.symm

/-- `Pk(A, p)` is stored by a step of `Register_pk` for `A`: `p = pk(l)` for a long-term
    key `l` of `A`. -/
theorem pk_from {h : Nat} {x p : Bytes} (hh : es[h]? = some (.st (.user (Fact.Pk x p)))) :
    ∃ (l : Bytes) (h' : Nat), p = pk(l) ∧ es[h']? = some (.st (.user (Fact.Ltk x l))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Pk.injEq] at hf
      refine ⟨_, pre.length + Register_pk.nFresh + 1 + 0, hf.2.symm, ?_⟩
      have := hstep.conc 0 (by simp [Register_pk])
      simpa [Register_pk, hf.1] using this
  · simp [Get_pk] at hc
  · simp [Reveal_ltk] at hc
  · simp only [Client_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
  · simp [Client_2] at hc
  · simp [Serv_1] at hc

/-- `Client_1(S, k)` is stored by a step of `Client_1` for `S`; `k` is its fresh value. -/
theorem client1_from {h : Nat} {s k : Bytes} (hh : es[h]? = some (.st (.user (Fact.Client_1 s k)))) :
    ∃ pre σ hs, StepAt rules es pre Client_1 σ hs ∧ σ.S = s ∧ k = freshValue (pre.length + 0) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Register_pk, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
  · simp [Get_pk] at hc
  · simp [Reveal_ltk] at hc
  · simp only [Client_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Client_1.injEq] at hf
      exact ⟨pre, σ, hs, hstep, hf.1, by (rw [← hf.2]; try dsimp only [Client_1.k]; rw [freshVec_get _ _ 0 (by decide)])⟩
  · simp [Client_2] at hc
  · simp [Serv_1] at hc

end Facts

/-- `Client_session_key_secrecy`, proven. `SessKeyC(S, k)` is logged by a step of
    `Client_2`, which consumed `Client_1(S, k)`; that fact comes from a step `T` of
    `Client_1`, whose fresh value is `k`. If no long-term key of `S` is revealed, the
    secrets `k` and `S`'s long-term keys stay safe: `Get_pk` sends public keys;
    `Reveal_ltk` sends the keys of other names; `T` sends `aenc(k, pk(l))` with `l` a key
    of `S`; the other steps of `Client_1` send other fresh values; `Serv_1` sends a hash;
    and the attacker's random values are other values. -/
theorem client_session_key_secrecy (ha : AttackerExact sig) : Client_session_key_secrecy := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  have hb : BytesDisjoint := bytes_disjoint
  intro tr hr _ _ ⟨S, k, i, j, hi, hj, hno⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Register_pk] at hact
  · simp [Get_pk] at hact
  · simp [Reveal_ltk] at hact
  · simp [Client_1] at hact
  · -- a step of `Client_2`: it consumed `Client_1(S, k)`
    simp only [Client_2, List.mem_singleton, Action.SessKeyC.injEq] at hact
    obtain ⟨rfl, rfl⟩ := hact
    have hl : hs.length = 2 := by have := hstep.checks.1; simpa [Client_2] using this
    match hs, hl with
    | [h1, h2], _ =>
      obtain ⟨-, hc1⟩ := hstep.prem (Prem.linear (.user (Fact.Client_1 σ.S σ.k)), h1) (by simp [Client_2])
      obtain ⟨preT, σT, hsT, hT, hS, hk⟩ := client1_from hes hc1
      -- the secrets: `k` and `S`'s long-term keys
      let Sec : Bytes → Prop := fun b =>
        b = σ.k ∨ ∃ h : Nat, es[h]? = some (.st (.user (Fact.Ltk σ.S b)))
      have hSec : ∀ b, Sec b → FreshAt rules es b := by
        rintro b (he | ⟨h, hh⟩)
        · rw [he, hk]; exact hT.freshAt (by decide)
        · obtain ⟨pre', σ', hs', hR, -, rfl, -⟩ := ltk_from hes hh
          exact hR.freshAt (by decide)
      -- a long-term key is not `k`, nor is a fresh value of another step of `Client_1`
      have reg_ne : ∀ {pre' : List (Entry Fact Action)} {σ' : Register_pk.Vars} {hs' : List Nat},
          StepAt rules es pre' Register_pk σ' hs' → freshValue (pre'.length + 0) 32 ≠ σ.k := by
        intro pre' σ' hs' hR he
        rw [hk] at he
        have := congrArg Tamarin.Rule.name (hR.fresh_unique rule_names_nodup hT (by decide) (by decide) he).2.1
        simp [Register_pk, Client_1] at this
      refine not_K_of_safe (Prot := fun _ => True) hd ha hb sig_builtin rfl hes hSec (fun n m _ hn => ?_) hj (.inl rfl)
      rcases net_origin hes hn with ⟨pre', s, hpfx, rfl, rfl⟩ | ⟨pre', r', σ', hs', o, ho, hstep', ho', rfl⟩
      · exact Safe.rand hb hSec hpfx
      · rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [Register_pk] at ho
        · -- `Get_pk` sends a public key
          simp only [Get_pk, List.length_cons, List.length_nil] at ho ho'
          obtain rfl : o = 0 := by omega
          simp only [List.getElem_cons_zero] at ho'
          subst ho'
          have hl : hs'.length = 1 := by have := hstep'.checks.1; simpa [Get_pk] using this
          match hs', hl with
          | [h3], _ =>
            obtain ⟨-, hpk⟩ := hstep'.prem (Prem.persistent (.user (Fact.Pk σ'.A σ'.pubkey)), h3) (by simp [Get_pk])
            obtain ⟨l, -, hpub, -⟩ := pk_from hes hpk
            rw [hpub]; exact Safe.app_hidden sig_builtin rfl (.inr (.inl rfl)) _
        · -- `Reveal_ltk` sends a long-term key, not one of `S`
          simp only [Reveal_ltk, List.length_cons, List.length_nil] at ho ho'
          obtain rfl : o = 0 := by omega
          simp only [List.getElem_cons_zero] at ho'
          subst ho'
          have hl : hs'.length = 1 := by have := hstep'.checks.1; simpa [Reveal_ltk] using this
          match hs', hl with
          | [h3], _ =>
            obtain ⟨-, hlt⟩ := hstep'.prem (Prem.persistent (.user (Fact.Ltk σ'.A σ'.ltk)), h3) (by simp [Reveal_ltk])
            obtain ⟨pre'', σ'', hs'', hR, -, hl', -⟩ := ltk_from hes hlt
            rw [hl']
            refine .atom _ (hb.app_rnd _ _) ?_
            rintro (he | ⟨h, hh⟩)
            · exact reg_ne hR he
            · rw [← hl'] at hh
              have hx := ltk_unique hes hlt hh
              refine hno ⟨_, (actionAt_build hd es _ _).2 ⟨_, hstep'.event, ?_⟩⟩
              simp [Rule.instAt, mkInstance, Reveal_ltk, hx]
        · -- `Client_1` sends `aenc(k', pk(l))`
          simp only [Client_1, List.length_cons, List.length_nil] at ho ho'
          obtain rfl : o = 0 := by omega
          simp only [List.getElem_cons_zero] at ho'
          subst ho'
          have hl : hs'.length = 1 := by have := hstep'.checks.1; simpa [Client_1] using this
          match hs', hl with
          | [h3], _ =>
            obtain ⟨-, hpk⟩ := hstep'.prem (Prem.persistent (.user (Fact.Pk σ'.S σ'.pkS)), h3) (by simp [Client_1])
            obtain ⟨l, h', hpkS, hlt⟩ := pk_from hes hpk
            rw [app_node sig_builtin rfl (by decide), hpkS, app_node sig_builtin rfl (by decide),
              Client_1.k, freshVec_get _ _ 0 (by decide)]
            by_cases hp : pre'.length = preT.length
            · -- `T` itself: encrypted for `S`
              have hS' : σ'.S = σT.S := by
                have := hstep'.conc_eq hT hp 0 (by simp [Client_1]) (by simp [Client_1])
                simp only [Client_1, List.getElem_cons_zero, Fact.Client_1.injEq] at this
                exact this.1
              rw [hS', hS] at hlt
              exact .aenc _ _ (.inr ⟨_, hlt⟩) trivial
            · -- another step: its fresh value is not secret
              refine .app _ _ ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro a (rfl | rfl)
              · refine .atom _ (hb.app_rnd _ _) ?_
                rintro (he | ⟨h, hh⟩)
                · rw [hk] at he
                  exact hp (hstep'.fresh_unique rule_names_nodup hT (by decide) (by decide) he).1
                · obtain ⟨pre'', σ'', hs'', hR, -, hl', -⟩ := ltk_from hes hh
                  have := congrArg Tamarin.Rule.name
                    (hstep'.fresh_unique rule_names_nodup hR (by decide) (by decide) hl').2.1
                  simp [Client_1, Register_pk] at this
              · exact .hidden _ _ (.inr (.inl rfl))
        · simp [Client_2] at ho
        · -- `Serv_1` sends a hash
          simp only [Serv_1, List.length_cons, List.length_nil] at ho ho'
          obtain rfl : o = 0 := by omega
          simp only [List.getElem_cons_zero] at ho'
          subst ho'
          exact Safe.app_hidden sig_builtin rfl (.inl rfl) _
  · simp [Serv_1] at hact

end FirstExample.Proofs
