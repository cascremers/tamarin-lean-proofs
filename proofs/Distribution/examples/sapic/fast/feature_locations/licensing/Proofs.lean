/-
  `attested_comput`, `unique` and `final` of
  `examples/sapic/fast/feature-locations/licensing.spthy` (software licensing: a party `p` at the
  location `<'loc', pk(skV)>` reports a session key to a vendor, receives the program, and runs it on
  an input only with a token that the vendor confirms), on Tamarin's translation of the processes,
  without hypotheses.

  `Poutput(input, token)` is logged by `p` after it received `senc(ok(x, tkn(token)), k)` for its
  fresh `x` and its session key `k`. The proof is one invariant on the attacker's knowledge (`KU`),
  at each prefix of the trace, for every visible subterm (`SapicLocKit`):
  * a report `rep(m, <'loc', y>)` is `rep(aenc(k, pk(sk)), <'loc', pk(sk)>)` for a session key `k`
    that `p` generated after receiving `pk(sk)` (`rep` is private; `ReportRule` reports only for
    locations with `fst(loc) ≠ 'loc'`);
  * a vendor's key `skV`, a secret session key (one that `p` generated for an honest vendor's
    `pk(skV)`), `p`'s fresh `x` and the licensed program `prog` are not known;
  * `senc(ok(y, tkn(t)), k)` under a secret key comes from the vendor that generated the token `t`
    and confirmed it for `y` (`VOk`; the vendor logged `Token(t)` before); `ok(y, …)` is never
    visible for a fresh `x` of `p`; `run(prog, i)` has a `Poutput(i, t)` before.
  The attacker cannot take apart `pk`, `prg`, `tkn`, `ask`, `ok`, `run` (no equation does),
  `aenc(m, pk(skV))` and `senc(m, k)` under a secret key, so their arguments are not visible
  (`Hide`). The vendor's check makes its key a secret session key of `p`. So `p`'s
  `senc(ok(x, tkn(token)), k)` comes from the vendor (with a secret `k`; with a known `k`, `ok(x, …)`
  would be visible): `attested_comput`. A token is confirmed once (the vendor's states are keyed by
  the fresh token) for one `x`, which identifies `p`'s step: `unique`. `final`: the attacker knows
  `run(prog, inp)` only from `p`'s output, after `Poutput(inp, token)`.
-/
import Distribution.examples.sapic.fast.feature_locations.licensing.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicLocKit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX Tamarin.SapicLoc
open Tamarin.Notation

namespace licensing

#tamarin_disjointness

#sapic_origin_kit

/-! ## Terms -/

theorem locSig : LocSig sig where
  rules := by with_unfolding_all rfl
  ms := sig_multiset
  dh := sig_dh
  xor := sig_xor
  ac := sig_ac
  rep_priv := by
    intro n
    have h : ∀ s ∈ sig.funs, s.name = "rep" → s.priv = true := by with_unfolding_all decide
    simp only [Semantics.Signature.isPublic, List.any_eq_false]
    intro s hs
    by_cases hn : s.name = "rep"
    · simp [h s hs hn]
    · simp [hn]
  check_rep_destr := by with_unfolding_all decide

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs := loc_app_node locSig (by decide) xs
theorem app_rep (xs : List Bytes) : Tamarin.app sig "rep" xs = node "rep" xs := loc_app_node locSig (by decide) xs
theorem app_aenc (xs : List Bytes) : Tamarin.app sig "aenc" xs = node "aenc" xs := loc_app_node locSig (by decide) xs
theorem app_pk (xs : List Bytes) : Tamarin.app sig "pk" xs = node "pk" xs := loc_app_node locSig (by decide) xs
theorem app_senc (xs : List Bytes) : Tamarin.app sig "senc" xs = node "senc" xs := loc_app_node locSig (by decide) xs
theorem app_prg (xs : List Bytes) : Tamarin.app sig "prg" xs = node "prg" xs := loc_app_node locSig (by decide) xs
theorem app_tkn (xs : List Bytes) : Tamarin.app sig "tkn" xs = node "tkn" xs := loc_app_node locSig (by decide) xs
theorem app_ask (xs : List Bytes) : Tamarin.app sig "ask" xs = node "ask" xs := loc_app_node locSig (by decide) xs
theorem app_ok (xs : List Bytes) : Tamarin.app sig "ok" xs = node "ok" xs := loc_app_node locSig (by decide) xs
theorem app_run (xs : List Bytes) : Tamarin.app sig "run" xs = node "run" xs := loc_app_node locSig (by decide) xs

/-! ## The attacker of the theory (as `Distribution/examples/sapic/fast/feature_locations/AKE/Proofs.lean`) -/

-- `whole_cases` and `base_cases`, proven for this theory
#tamarin_attacker_cases

/-- A message on the network of a prefix of `es` is a message on the network of `es`. -/
theorem net_of_base {es pre : List (Entry Fact Action)} (hp : pre <+: es) {x : Bytes}
    (hx : (build pre).BaseAttackerKnows x) : ∃ i, i < pre.length ∧ es[i]? = some (.net x) := by
  obtain ⟨i, hi⟩ := base_cases hx
  rw [at?_build_net trace_disjoint] at hi
  cases hn : pre[i]? with
  | none => rw [hn] at hi; cases hi
  | some e =>
    rw [hn] at hi
    cases e <;> simp only [Option.bind_some, Entry.net?, Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at hi
    rename_i m
    have hm : m = x := congrArg Network.TracePart.Exec.msg hi
    subst hm
    have hil := (List.getElem?_eq_some_iff.1 hn).1
    exact ⟨i, hil, by rw [getElem?_of_prefix hp hil]; exact hn⟩

/-! ## Who generated which value -/

/-- `p` generated the session key `k` after receiving `pk(sk)`: its state
    `State_1111111(prog, k, sk)` after `new shared_key` is stored at `w`. -/
def PSAt (es : List (Entry Fact Action)) (w : Nat) (k sk : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_1111111 i k sk)))

def PSess (es : List (Entry Fact Action)) (k sk : Bytes) : Prop := ∃ w, PSAt es w k sk

/-- `x` is a fresh `x` of `p`: its state `State_11111111111111(…, x)` after `new x` is stored at `w`. -/
def PXAt (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop :=
  ∃ a0 a1 a2 a3 a4 a5 : Bytes, es[w]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 x)))

def PX (es : List (Entry Fact Action)) (x : Bytes) : Prop := ∃ w, PXAt es w x

/-- `sk` is a vendor's key: its state `State_112111(prog, sk)` after `new skV` is stored at `w`. -/
def VKAt (es : List (Entry Fact Action)) (w : Nat) (sk : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_112111 i sk)))

def VKey (es : List (Entry Fact Action)) (sk : Bytes) : Prop := ∃ w, VKAt es w sk

/-- `p` is the licensed program: the state `State_1(prog)` after `new prog` is stored. -/
def ProgV (es : List (Entry Fact Action)) (p : Bytes) : Prop :=
  ∃ w : Nat, es[w]? = some (.st (.user (Fact.State_1 p)))

/-- A secret session key: one that `p` generated for an honest vendor's `pk(skV)`. -/
def Secret (es : List (Entry Fact Action)) (k : Bytes) : Prop := ∃ sk, PSess es k sk ∧ VKey es sk

/-- The vendor with key `skV` passed its check on `<aenc(k, pk(skV)), signed>`: its state
    `State_1121111111(prog, signed, k, skV)` is stored at `w`. -/
def VCAt (es : List (Entry Fact Action)) (w : Nat) (skV k signed : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_1121111111 i signed k skV)))

/-- The vendor generated the token `t`: its state `State_112111111111111(…, t)` after
    `event Token(t)` is stored at `w`. -/
def TAt (es : List (Entry Fact Action)) (w : Nat) (t : Bytes) : Prop :=
  ∃ a0 a1 a2 a3 : Bytes, es[w]? = some (.st (.user (Fact.State_112111111111111 a0 a1 a2 a3 t)))

theorem ps_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2)))) : PSAt es u a1 a2 := ⟨a0, h⟩
theorem px_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : PXAt es u a6 :=
  ⟨a0, a1, a2, a3, a4, a5, h⟩
theorem vk_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111 a0 a1)))) : VKAt es u a1 := ⟨a0, h⟩
theorem vc_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111111 a0 a1 a2 a3)))) : VCAt es u a3 a2 a1 := ⟨a0, h⟩
theorem vt_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111111111 a0 a1 a2 a3 a4)))) : TAt es u a4 :=
  ⟨a0, a1, a2, a3, h⟩

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-! ### Each process position back to where a value was set

  `ps_F`: a state `F` of `p` holds the session key that `p` generated for its `skV`; `px_F`: `p`'s
  fresh `x`; `vk_F`: the vendor's key; `vc_F`: a vendor state after the check holds the checked
  values; `vt_F`: the vendor's token, after `event Token`. Each follows the state facts back, one
  step each. -/

theorem ps_State_11111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ PSAt es w a1 a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ps_base h1⟩

theorem ps_State_111111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ PSAt es w a1 a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PSAt es w a2 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_Semistate_11111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PSAt es w a2 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_11111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PSAt es w a2 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := ps_Semistate_11111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_11111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_1111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_11111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_1111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_11111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ps_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PSAt es w a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ps_State_1111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem px_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PXAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, px_base h1⟩

theorem px_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PXAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := px_State_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem px_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PXAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := px_State_1111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_1121111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111 a0 a1)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_1121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vk_base h1⟩

theorem vk_State_11211111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11211111 a0 a1)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_11211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_1121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_112111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_112111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_11211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_1121111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_112111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_11211111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11211111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vc_base h1⟩

theorem vc_State_112111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_112111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_11211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_Semistate_1121111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1121111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_112111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1121111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1121111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vc_Semistate_1121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_11211111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11211111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11211111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_112111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_112111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_11211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1121111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_112111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_11211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11211111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ VCAt es w a4 a3 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_112111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ VCAt es w a4 a3 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_112111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_11211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vt_State_1121111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1121111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ TAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vt_base h1⟩

theorem vt_State_11211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11211111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ TAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vt_State_1121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vt_State_112111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_112111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ TAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_112111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vt_State_11211111111111111 hes h1
  exact ⟨w, by omega, hr⟩


end Chains

/-! ## The invariant -/

/-- What the attacker cannot take apart: the arguments of `pk`, `prg`, `tkn`, `ask`, `ok` and `run`
    (no equation extracts them), `aenc(m, pk(sk))` for a vendor's key `sk`, `senc(m, k)` for a secret
    session key `k`. -/
def Hide (es : List (Entry Fact Action)) (f : String) (args : List Bytes) : Prop :=
  f = "pk" ∨ f = "prg" ∨ f = "tkn" ∨ f = "ask" ∨ f = "ok" ∨ f = "run" ∨
    (f = "aenc" ∧ ∃ m sk, args = [m, node "pk" [sk]] ∧ VKey es sk) ∨
    (f = "senc" ∧ ∃ m k, args = [m, k] ∧ Secret es k)

/-- The vendor confirmed the token `t` for `y` before position `n`: its state
    `State_112111111111111111(…, t, y)` after `if tkn(t) = tkn(token2)` is stored there. -/
def VOk (es : List (Entry Fact Action)) (n : Nat) (y t : Bytes) : Prop :=
  ∃ w, w < n ∧ ∃ a0 a1 a2 a3 a4 : Bytes, es[w]? = some (.st (.user (Fact.State_112111111111111111 a0 a1 a2 a3 a4 t y)))

/-- `Poutput(i, t)` is logged before position `n`, for some `t`. -/
def PoutAt (es : List (Entry Fact Action)) (n : Nat) (i : Bytes) : Prop :=
  ∃ j t, j < n ∧ ActionAt (build es) j (LAction.user (Action.Poutput i t))

/-- The property of a visible subterm `s` of what the attacker knows at a prefix of length `n`. -/
def Ok (es : List (Entry Fact Action)) (n : Nat) (s : Bytes) : Prop :=
  ¬ VKey es s ∧ ¬ Secret es s ∧ ¬ PX es s ∧ ¬ ProgV es s ∧
  (∀ m y, s = node "rep" [m, node "pair" [pub "loc", y]] →
    ∃ k sk, y = node "pk" [sk] ∧ m = node "aenc" [k, node "pk" [sk]] ∧ PSess es k sk) ∧
  (∀ k y t, s = node "senc" [node "ok" [y, node "tkn" [t]], k] → Secret es k → VOk es n y t) ∧
  (∀ p i, s = node "run" [p, i] → ProgV es p → PoutAt es n i) ∧
  (∀ a b, s = node "ok" [a, b] → ¬ PX es a) ∧
  (∀ args, s ≠ node "check_rep" args)

abbrev Inv (es : List (Entry Fact Action)) (n : Nat) : Bytes → Prop := VisInv (Hide es) (Ok es n)

theorem VOk.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {y t : Bytes}
    (h : VOk es n y t) : VOk es n' y t :=
  let ⟨w, hw, h⟩ := h; ⟨w, by omega, h⟩

theorem PoutAt.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {i : Bytes}
    (h : PoutAt es n i) : PoutAt es n' i :=
  let ⟨j, t, hj, h⟩ := h; ⟨j, t, by omega, h⟩

theorem Ok.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {s : Bytes} (h : Ok es n s) :
    Ok es n' s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   fun k y t hs hk => (h.2.2.2.2.2.1 k y t hs hk).mono hn,
   fun p i hs hp => (h.2.2.2.2.2.2.1 p i hs hp).mono hn, h.2.2.2.2.2.2.2⟩

theorem hide_pair {es : List (Entry Fact Action)} (x y : Bytes) : ¬ Hide es "pair" [x, y] := by
  simp [Hide]

theorem hide_rep {es : List (Entry Fact Action)} (m y : Bytes) : ¬ Hide es "rep" [m, y] := by
  simp [Hide]

section Atoms

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `v` is the fresh value of a step of rule `r`. -/
def FreshOf (es : List (Entry Fact Action)) (r : Rule Fact Action) (v : Bytes) : Prop :=
  ∃ q σ hs, StepAt rules es q r σ hs ∧ v = freshValue (q.length + 0) 32

omit hes in
theorem fresh_of_vkey {sk : Bytes} (hes : ReachableE rules es) (h : VKey es sk) : FreshOf es newskV_0_11211 sk := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, e⟩ := origin_State_112111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newskV_0_11211.«skV.2»]; exact freshVec_get _ _ 0 (by decide)

omit hes in
theorem fresh_of_psess {k sk : Bytes} (hes : ReachableE rules es) (h : PSess es k sk) :
    FreshOf es newsharedkey_0_111111 k := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, e, -⟩ := origin_State_1111111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newsharedkey_0_111111.«shared_key.1»]; exact freshVec_get _ _ 0 (by decide)

omit hes in
theorem fresh_of_px {x : Bytes} (hes : ReachableE rules es) (h : PX es x) : FreshOf es newx_0_1111111111111 x := by
  obtain ⟨w, a0, a1, a2, a3, a4, a5, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, -, -, -, -, -, e⟩ := origin_State_11111111111111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newx_0_1111111111111.«x.1»]; exact freshVec_get _ _ 0 (by decide)

omit hes in
theorem fresh_of_prog {p : Bytes} (hes : ReachableE rules es) (h : ProgV es p) : FreshOf es newprog_0_ p := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, e⟩ := origin_State_1 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newprog_0_.«prog.1»]; exact freshVec_get _ _ 0 (by decide)

/-- A value that is none of the four kinds of fresh values is none of the secrets. -/
theorem not_secrets {b : Bytes} (h : ∀ r, FreshOf es r b → r = newskV_0_11211 ∨ r = newsharedkey_0_111111 ∨
      r = newx_0_1111111111111 ∨ r = newprog_0_ → False) :
    ¬ VKey es b ∧ ¬ Secret es b ∧ ¬ PX es b ∧ ¬ ProgV es b :=
  ⟨fun hv => h _ (fresh_of_vkey hes hv) (.inl rfl),
   fun ⟨_, hs, _⟩ => h _ (fresh_of_psess hes hs) (.inr (.inl rfl)),
   fun hx => h _ (fresh_of_px hes hx) (.inr (.inr (.inl rfl))),
   fun hp => h _ (fresh_of_prog hes hp) (.inr (.inr (.inr rfl)))⟩

theorem not_secrets_node {f : String} {args : List Bytes} :
    ¬ VKey es (node f args) ∧ ¬ Secret es (node f args) ∧ ¬ PX es (node f args) ∧ ¬ ProgV es (node f args) :=
  not_secrets hes (fun r ⟨q, σ, hs, _, he⟩ _ => node_ne_fresh bytes_disjoint _ _ _ _ he)

theorem not_secrets_lit (l : ByteArray) :
    ¬ VKey es (Literal.literalToBytes l) ∧ ¬ Secret es (Literal.literalToBytes l) ∧
      ¬ PX es (Literal.literalToBytes l) ∧ ¬ ProgV es (Literal.literalToBytes l) :=
  not_secrets hes (fun r ⟨q, σ, hs, _, he⟩ _ => lit_ne_fresh bytes_disjoint _ _ _ he)

theorem not_secrets_rand {pre' : List (Entry Fact Action)} {s : Nat}
    (hp : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) :
    ¬ VKey es (freshValue pre'.length s) ∧ ¬ Secret es (freshValue pre'.length s) ∧
      ¬ PX es (freshValue pre'.length s) ∧ ¬ ProgV es (freshValue pre'.length s) := by
  refine not_secrets hes (fun r ⟨q, σ, hs, hst, he⟩ hr => ?_)
  have h0 : 0 < r.nFresh := by rcases hr with rfl | rfl | rfl | rfl <;> decide
  exact hst.fresh_ne_rand h0 hp he.symm

theorem ok_atom {n : Nat} {b : Bytes} (hb : b.view? AppF = none)
    (h : ¬ VKey es b ∧ ¬ Secret es b ∧ ¬ PX es b ∧ ¬ ProgV es b) : Ok es n b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun m y hm => (by rw [hm, node_view] at hb; cases hb),
   fun k y t hm => (by rw [hm, node_view] at hb; cases hb), fun p i hm => (by rw [hm, node_view] at hb; cases hb),
   fun a b' hm => (by rw [hm, node_view] at hb; cases hb), fun args hm => (by rw [hm, node_view] at hb; cases hb)⟩

/-- A node, with its own conditions. -/
theorem ok_node {n : Nat} {f : String} {args : List Bytes} (hf : f ≠ "rep") (hc : f ≠ "check_rep")
    (hs : ∀ k y t, node f args = node "senc" [node "ok" [y, node "tkn" [t]], k] → Secret es k → VOk es n y t)
    (hr : ∀ p i, node f args = node "run" [p, i] → ProgV es p → PoutAt es n i)
    (ho : ∀ a b, node f args = node "ok" [a, b] → ¬ PX es a) : Ok es n (node f args) :=
  let h := not_secrets_node hes (f := f) (args := args)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun m y hm => absurd (node_inj hm).1 hf, hs, hr, ho,
   fun args' he => absurd (node_inj he).1 hc⟩

/-- A node of another symbol than `rep`, `check_rep`, `senc`, `run` and `ok`. -/
theorem ok_plain {n : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "rep" ∧ f ≠ "check_rep" ∧ f ≠ "senc" ∧ f ≠ "run" ∧ f ≠ "ok") : Ok es n (node f args) :=
  ok_node hes hf.1 hf.2.1 (fun _ _ _ he => absurd (node_inj he).1 hf.2.2.1)
    (fun _ _ he => absurd (node_inj he).1 hf.2.2.2.1) (fun _ _ he => absurd (node_inj he).1 hf.2.2.2.2)

/-- A ciphertext `senc(m, k)` whose message is no `ok(…)`. -/
theorem ok_senc_plain {n : Nat} {m k : Bytes} (hm : ∀ y t, m ≠ node "ok" [y, node "tkn" [t]]) :
    Ok es n (node "senc" [m, k]) :=
  ok_node hes (by decide) (by decide) (fun k' y t he => by
      obtain ⟨-, he⟩ := node_inj he
      simp only [List.cons.injEq, and_true] at he
      exact absurd he.1 (hm y t))
    (fun _ _ he => absurd (node_inj he).1 (by decide)) (fun _ _ he => absurd (node_inj he).1 (by decide))

theorem psess_unique (hl : LinearE es) {k sk sk' : Bytes} (h : PSess es k sk) (h' : PSess es k sk') : sk = sk' := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨w', i', hw'⟩ := h'
  obtain rfl := same_State_1111111_1 hes hl hw hw'
  rw [hw] at hw'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.State_1111111.injEq] at hw'
  exact hw'.2.2

/-- A session key of `p` for a key `sk` that is no vendor's: a fresh value that is no secret. -/
theorem ok_sess (hl : LinearE es) {n : Nat} {k sk : Bytes} (hps : PSess es k sk) (hv : ¬ VKey es sk) :
    Ok es n k := by
  obtain ⟨q, σ, hs, hst, hk⟩ := fresh_of_psess hes hps
  have hne : ∀ r : Rule Fact Action, r.name ≠ newsharedkey_0_111111.name → 0 < r.nFresh → ¬ FreshOf es r k := by
    rintro r hn h0 ⟨q', σ', hs', hst', he⟩
    exact hst'.fresh_ne rule_names_nodup hst h0 (by decide) hn (he.symm.trans hk)
  exact ok_atom hes (by rw [hk]; exact bytes_disjoint.app_rnd _ _)
    ⟨fun h => hne _ (by decide) (by decide) (fresh_of_vkey hes h),
     fun ⟨sk', hs', hv'⟩ => hv (by rw [psess_unique hes hl hps hs']; exact hv'),
     fun h => hne _ (by decide) (by decide) (fresh_of_px hes h),
     fun h => hne _ (by decide) (by decide) (fresh_of_prog hes h)⟩

/-- A report for a location whose first component is not `'loc'` (by `ReportRule`). -/
theorem ok_report {n : Nat} {x l : Bytes} (hl : Tamarin.app sig "fst" [l] ≠ pub "loc") :
    Ok es n (node "rep" [x, l]) :=
  let h := not_secrets_node hes (f := "rep") (args := [x, l])
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun m y hm => by
    obtain ⟨-, he⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at he
    rw [he.2, loc_app_fst locSig] at hl
    exact absurd rfl hl,
   fun _ _ _ he => absurd (node_inj he).1 (by decide), fun _ _ he => absurd (node_inj he).1 (by decide),
   fun _ _ he => absurd (node_inj he).1 (by decide), fun args he => absurd (node_inj he).1 (by decide)⟩

theorem hide_aenc {n : Nat} {m k : Bytes} (hk : Ok es n k) : ¬ Hide es "aenc" [m, node "pk" [k]] := by
  rintro (h | h | h | h | h | h | ⟨-, m', sk, he, hv⟩ | ⟨h, -⟩)
  all_goals try (simp at h; done)
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, he⟩ := he
  obtain ⟨-, he⟩ := node_inj he
  simp only [List.cons.injEq, and_true] at he
  exact hk.1 (by rw [he]; exact hv)

theorem hide_senc {n : Nat} {m k : Bytes} (hk : Ok es n k) : ¬ Hide es "senc" [m, k] := by
  rintro (h | h | h | h | h | h | ⟨h, -⟩ | ⟨-, m', k', he, hv⟩)
  all_goals try (simp at h; done)
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, rfl⟩ := he
  exact hk.2.1 hv

end Atoms

/-! ## The contexts of the outputs and checks -/

section Ctx

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `p` before its output `<aenc(k, pk(sk)), rep(…)>`: it generated `k` for `sk`. -/
theorem p_out1_ctx {u : Nat} {a0 a1 a2 : Bytes} (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2)))) :
    PSess es a1 a2 :=
  let ⟨w, _, hw⟩ := ps_State_11111111 hes h; ⟨w, hw⟩

/-- `p` before its output `senc(ask(x, tkn(token)), k)`: it generated `k` for `sk`. -/
theorem p_out2_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : PSess es a3 a4 :=
  let ⟨w, _, hw⟩ := ps_State_11111111111111 hes h; ⟨w, hw⟩

/-- `p` before its output `run(prog2, input)`: it logged `Poutput(input, token)` before. -/
theorem p_out3_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6)))) :
    ∃ j, j < u ∧ ActionAt (build es) j (LAction.user (Action.Poutput a0 a5)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  exact ⟨_, by omega, act_of_step trace_disjoint hst (a := Action.Poutput σ.«input.1» σ.«token.1»)
    (by simp [eventPoutputinputtoken_0_1111111111111111])⟩

/-- `p` before `event Poutput(input, token)`: it received `senc(ok(x, tkn(token)), k)` for its fresh
    `x` and the key `k` it generated for `sk`. -/
theorem p_pout_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6)))) :
    (∃ u', u' < u ∧ es[u']? = some (.st (.In (node "senc" [node "ok" [a6, node "tkn" [a5]], a3])))) ∧
    PX es a6 ∧ PSess es a3 a4 := by
  have hps := ps_State_1111111111111111 hes h
  have hpx := px_State_1111111111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem1_linear hst rfl
  exact ⟨⟨u1, by omega, by simpa only [app_senc, app_ok, app_tkn] using h1⟩,
    let ⟨w, _, hw⟩ := hpx; ⟨w, hw⟩, let ⟨w, _, hw⟩ := hps; ⟨w, hw⟩⟩

/-- **A vendor that passed its check holds a secret session key** (given the invariant for what it
    received before the check). -/
theorem vc_secret (hl : LinearE es) (hr : Restrictions (build es)) {n w : Nat} {skV k signed : Bytes}
    (hw : VCAt es w skV k signed)
    (hknown : ∀ u m, u < w → es[u]? = some (.st (.In m)) → Inv es n m) : Secret es k := by
  obtain ⟨i, hw⟩ := hw
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1121111111 hes hw
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst
    (a := Action.Pred_Eq aenc(σ.«shared_key.2», pk(σ.«skV.2»)) (check_rep(σ.«signed.1», ⟪pub "loc", pk(σ.«skV.2»)⟫)))
    (by simp [ifaencsharedkeypkskVcheckrepsignedlocpkskV_0_112111111]))
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst rfl
  have hvk := vk_State_112111111 hes h2
  obtain ⟨q, σ', hs', hst', hq, e0, e1, e2, e3⟩ := origin_State_112111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst' rfl
  have hin := hknown u3 _ (by omega) h3
  rw [e1, e2, e3] at hin
  simp only [Tamarin.tuple, app_pair, app_aenc, app_pk] at hin
  have hsg := (hin.arg (hide_pair _ _) (a := σ.«signed.1») (by simp)).self
  simp only [Tamarin.tuple, app_pair, app_aenc, app_pk] at heq
  rcases loc_app_check_rep locSig σ.«signed.1» (node "pair" [pub "loc", node "pk" [σ.«skV.2»]]) with hc | ⟨m, hrep, he⟩
  · rw [hc] at heq; exact absurd (node_inj heq).1 (by decide)
  · rw [he] at heq
    obtain ⟨k', sk, hy, hm, hps⟩ := hsg.2.2.2.2.1 m _ hrep
    obtain ⟨-, hy⟩ := node_inj hy
    simp only [List.cons.injEq, and_true] at hy
    rw [← heq, ← hy] at hm
    obtain ⟨-, hm⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at hm
    obtain ⟨w', -, hv⟩ := hvk
    exact ⟨σ.«skV.2», by rw [hm, hy]; exact hps, w', hv⟩

/-- The vendor's state after its token check: it logged `Token(token)` before. -/
theorem vtok {w : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[w]? = some (.st (.user (Fact.State_112111111111111111 a0 a1 a2 a3 a4 a5 a6)))) :
    ∃ j, j < w ∧ ActionAt (build es) j (LAction.user (Action.Token a5)) := by
  obtain ⟨w', hw', b0, b1, b2, b3, h'⟩ := vt_State_112111111111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_112111111111111 hes h'
  exact ⟨_, by omega, act_of_step trace_disjoint hst (a := Action.Token σ.«token.2»)
    (by simp [eventTokentoken_0_11211111111111])⟩

end Ctx

/-! ## The attacker's knowledge -/

/-- The four kinds of secrets. -/
theorem hide_senc_of {es : List (Entry Fact Action)} {m k : Bytes} (h : Secret es k) : Hide es "senc" [m, k] :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, _, _, rfl, h⟩))))))

/-- **What the attacker knows at every prefix `pre` of a trace has the invariant**, with its events
    before the end of `pre`. -/
theorem knows_ok {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hr : Restrictions (build es)) :
    ∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) → Inv es pre.length b := by
  refine knows_prefix_inductionP (fun pre hp ih b hk => ?_)
  have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) →
      Inv es pre.length m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact (ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk').mono
      (fun s hs => hs.mono (by omega))
  have plain : ∀ {f : String} {args : List Bytes}, f ≠ "rep" ∧ f ≠ "check_rep" ∧ f ≠ "senc" ∧ f ≠ "run" ∧ f ≠ "ok" →
      Hide es f args → Inv es pre.length (node f args) :=
    fun hf hH => visInv_node (ok_plain hes hf) (fun h => absurd hH h)
  refine Bytes.AttackerKnows.induction (Inv es pre.length) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact visInv_atom (bytes_disjoint.app_lit l) (ok_atom hes (bytes_disjoint.app_lit l) (not_secrets_lit hes l))
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · refine visInv_app locSig (fun f' args' hf hc' hargs' => ok_node hes hf hc' ?_ ?_ ?_)
          hide_pair hide_rep (fun m k hk => hide_aenc hes hk.self) (fun m k hk => hide_senc hes hk.self) hc hargs
        · intro k y t he hk
          obtain ⟨-, rfl⟩ := node_inj he
          exact absurd hk (hargs' k (by simp)).self.2.1
        · intro p i he hp
          obtain ⟨-, rfl⟩ := node_inj he
          exact absurd hp (hargs' p (by simp)).self.2.2.2.1
        · intro a b he ha
          obtain ⟨-, rfl⟩ := node_inj he
          exact (hargs' a (by simp)).self.2.2.1 ha
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨n, hn, hnet⟩ := net_of_base hp hx
    rcases net_origin hes hnet with ⟨pre', s, hpfx, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, ho', hpos⟩
    · exact visInv_atom (bytes_disjoint.app_rnd _ _)
        (ok_atom hes (bytes_disjoint.app_rnd _ _) (not_secrets_rand hes hpfx))
    · subst ho'
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, newprog_0_, eventAuthprog_0_1, p_0_11, p_0_111, p_1_111, p_0_1111, inpkskV_0_11111, newsharedkey_0_111111, eventSessionPpkskVsharedkey_0_1111111, insencprgprogsharedkey_0_111111111, p_0_1111111111, p_1_1111111111, ininput_0_11111111111, insenctkntokensharedkey_0_111111111111, newx_0_1111111111111, insencokxtkntokensharedkey_0_111111111111111, eventPoutputinputtoken_0_1111111111111111, p_0_111111111111111111, p_0_112, p_1_112, vendorprog_0_1121, newskV_0_11211, eventHonestPpkskV_0_112111, inaencsharedkeypkskVsigned_0_11211111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_0_112111111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_1_112111111, eventSessionVpkskVsharedkey_0_1121111111, p_0_112111111111, p_1_112111111111, newtoken_0_1121111111111, eventTokentoken_0_11211111111111, insencaskxtkntokensharedkey_0_1121111111111111, iftkntokentkntoken_0_11211111111111111, iftkntokentkntoken_1_11211111111111111, p_0_1121111111111111111, p_0_112111111111111112, p_0_1121111112] at ho; done)
      · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `fst(loc) ≠ 'loc'`
        simp only [ReportRule, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
        have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
        have hxl := known_in (by omega) hin
        simp only [Tamarin.tuple, app_pair] at hxl
        have hloc : Tamarin.app sig "fst" [σ.loc] ≠ pub "loc" :=
          hr.1 _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 (Tamarin.app sig "fst" [σ.loc]))
            (by simp [ReportRule]))
        simp only [ReportRule, List.getElem_cons_zero, app_rep]
        refine visInv_node (ok_report hes hloc) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hxl.arg (hide_pair _ _) (by simp)
        · exact hxl.arg (hide_pair _ _) (by simp)
      · -- `p` outputs `<aenc(k, pk(skV)), rep(aenc(k, pk(skV)), <'loc', pk(skV)>)>`
        simp only [outaencsharedkeypkskVrepaencsharedkeypkskVlocpkskV_0_11111111, List.length_cons,
          List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        have hps := p_out1_ctx hes h1
        have hka : σ.«shared_key.1».view? AppF = none := by
          obtain ⟨q, σq, hsq, -, hk⟩ := fresh_of_psess hes hps
          rw [hk]; exact bytes_disjoint.app_rnd _ _
        have hpk : Inv es pre.length (node "pk" [σ.«skV.1»]) := plain (by decide) (.inl rfl)
        have haenc : Inv es pre.length (node "aenc" [σ.«shared_key.1», node "pk" [σ.«skV.1»]]) := by
          refine visInv_node (ok_plain hes (by decide)) (fun hH a ha => ?_)
          have hv : ¬ VKey es σ.«skV.1» := fun hv => hH (.inr (.inr (.inr (.inr (.inr (.inr (.inl
            ⟨rfl, _, _, rfl, hv⟩)))))))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact visInv_atom hka (ok_sess hes hl hps hv)
          · exact hpk
        simp only [outaencsharedkeypkskVrepaencsharedkeypkskVlocpkskV_0_11111111, List.getElem_cons_zero,
          Tamarin.tuple, app_pair, app_rep, app_aenc, app_pk]
        refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact haenc
        · have hok : Ok es pre.length (node "rep" [node "aenc" [σ.«shared_key.1», node "pk" [σ.«skV.1»]],
              node "pair" [pub "loc", node "pk" [σ.«skV.1»]]]) := by
            refine ⟨(not_secrets_node hes).1, (not_secrets_node hes).2.1, (not_secrets_node hes).2.2.1,
              (not_secrets_node hes).2.2.2, fun m y hm => ?_,
              fun _ _ _ he => absurd (node_inj he).1 (by decide), fun _ _ he => absurd (node_inj he).1 (by decide),
              fun _ _ he => absurd (node_inj he).1 (by decide), fun args he => absurd (node_inj he).1 (by decide)⟩
            obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true] at hargs
            obtain ⟨-, hy⟩ := node_inj hargs.2
            simp only [List.cons.injEq, and_true, true_and] at hy
            exact ⟨σ.«shared_key.1», σ.«skV.1», hy.symm, hargs.1.symm, hps⟩
          refine visInv_node hok (fun _ a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact haenc
          · refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact visInv_atom (bytes_disjoint.app_lit _)
                (ok_atom hes (bytes_disjoint.app_lit _) (not_secrets_lit hes _))
            · exact hpk
      · -- `p` outputs `senc(ask(x, tkn(token)), k)`
        simp only [outsencaskxtkntokensharedkey_0_11111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        have hps := p_out2_ctx hes h1
        have hka : σ.«shared_key.1».view? AppF = none := by
          obtain ⟨q, σq, hsq, -, hk⟩ := fresh_of_psess hes hps
          rw [hk]; exact bytes_disjoint.app_rnd _ _
        simp only [outsencaskxtkntokensharedkey_0_11111111111111, List.getElem_cons_zero, app_senc, app_ask, app_tkn]
        refine visInv_node (ok_senc_plain hes (fun y t he => absurd (node_inj he).1 (by decide))) (fun hH a ha => ?_)
        have hv : ¬ VKey es σ.«skV.1» := fun hv => hH (hide_senc_of ⟨_, hps, hv⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact plain (by decide) (.inr (.inr (.inr (.inl rfl))))
        · exact visInv_atom hka (ok_sess hes hl hps hv)
      · -- `p` outputs `run(prog2, input)` after `Poutput(input, token)`
        simp only [outrunproginput_0_11111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outrunproginput_0_11111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨j, hj, hpo⟩ := p_out3_ctx hes h1
        simp only [outrunproginput_0_11111111111111111, List.getElem_cons_zero, app_run]
        refine visInv_node (ok_node hes (by decide) (by decide) (fun _ _ _ he => absurd (node_inj he).1 (by decide))
          (fun p i he _ => ?_) (fun _ _ he => absurd (node_inj he).1 (by decide)))
          (fun hH => absurd (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) hH)
        obtain ⟨-, he⟩ := node_inj he
        simp only [List.cons.injEq, and_true] at he
        rw [← he.2]
        exact ⟨j, _, by omega, hpo⟩
      · -- the vendor outputs `pk(skV)`, whose argument is hidden
        simp only [outpkskV_0_1121111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        simp only [outpkskV_0_1121111, List.getElem_cons_zero, app_pk]
        exact plain (by decide) (.inl rfl)
      · -- the vendor outputs `senc(prg(prog), k)` under its secret session key
        simp only [outsencprgprogsharedkey_0_11211111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencprgprogsharedkey_0_11211111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vc_State_11211111111 hes h1
        have hsec := vc_secret hes hl hr hvc (fun u m hu hm => known_in (by omega) hm)
        simp only [outsencprgprogsharedkey_0_11211111111, List.getElem_cons_zero, app_senc, app_prg]
        exact visInv_node (ok_senc_plain hes (fun y t he => absurd (node_inj he).1 (by decide)))
          (fun hH => absurd (hide_senc_of hsec) hH)
      · -- the vendor outputs `senc(tkn(token), k)` under its secret session key
        simp only [outsenctkntokensharedkey_0_112111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsenctkntokensharedkey_0_112111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vc_State_112111111111111 hes h1
        have hsec := vc_secret hes hl hr hvc (fun u m hu hm => known_in (by omega) hm)
        simp only [outsenctkntokensharedkey_0_112111111111111, List.getElem_cons_zero, app_senc, app_tkn]
        exact visInv_node (ok_senc_plain hes (fun y t he => absurd (node_inj he).1 (by decide)))
          (fun hH => absurd (hide_senc_of hsec) hH)
      · -- the vendor outputs `senc(ok(x, tkn(token)), k)` after its token check
        simp only [outsencokxtkntokensharedkey_0_112111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencokxtkntokensharedkey_0_112111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vc_State_112111111111111111 hes h1
        have hsec := vc_secret hes hl hr hvc (fun u m hu hm => known_in (by omega) hm)
        simp only [outsencokxtkntokensharedkey_0_112111111111111111, List.getElem_cons_zero, app_senc, app_ok,
          app_tkn]
        refine visInv_node (ok_node hes (by decide) (by decide) (fun k y t he _ => ?_)
          (fun _ _ he => absurd (node_inj he).1 (by decide)) (fun _ _ he => absurd (node_inj he).1 (by decide)))
          (fun hH => absurd (hide_senc_of hsec) hH)
        obtain ⟨-, he⟩ := node_inj he
        simp only [List.cons.injEq, and_true] at he
        obtain ⟨he1, -⟩ := he
        obtain ⟨-, he1⟩ := node_inj he1
        simp only [List.cons.injEq, and_true] at he1
        obtain ⟨rfl, he2⟩ := he1
        obtain ⟨-, he2⟩ := node_inj he2
        simp only [List.cons.injEq, and_true] at he2
        subst he2
        exact ⟨u1, by omega, _, _, _, _, _, h1⟩

/-! ## The lemmas -/

/-- **A `Poutput(i, t)` follows the vendor's confirmation of `t`** for the fresh `x` of `p`'s step. -/
theorem pout_core {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hr : Restrictions (build es)) {t1 : Nat} {i t : Bytes}
    (h : ActionAt (build es) t1 (LAction.user (Action.Poutput i t))) :
    ∃ x, (∃ u, u < t1 ∧ ∃ a1 a2 a3 a4 : Bytes,
      es[u]? = some (.st (.user (Fact.State_1111111111111111 i a1 a2 a3 a4 t x)))) ∧ VOk es t1 x t := by
  have hknown : ∀ u m, u < t1 → es[u]? = some (.st (.In m)) → Inv es t1 m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact (knows_ok hes hl hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk').mono
      (fun s hs => hs.mono (by omega))
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newprog_0_, eventAuthprog_0_1, p_0_11, p_0_111, p_1_111, p_0_1111, inpkskV_0_11111, newsharedkey_0_111111, eventSessionPpkskVsharedkey_0_1111111, outaencsharedkeypkskVrepaencsharedkeypkskVlocpkskV_0_11111111, insencprgprogsharedkey_0_111111111, p_0_1111111111, p_1_1111111111, ininput_0_11111111111, insenctkntokensharedkey_0_111111111111, newx_0_1111111111111, outsencaskxtkntokensharedkey_0_11111111111111, insencokxtkntokensharedkey_0_111111111111111, outrunproginput_0_11111111111111111, p_0_111111111111111111, p_0_112, p_1_112, vendorprog_0_1121, newskV_0_11211, eventHonestPpkskV_0_112111, outpkskV_0_1121111, inaencsharedkeypkskVsigned_0_11211111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_0_112111111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_1_112111111, eventSessionVpkskVsharedkey_0_1121111111, outsencprgprogsharedkey_0_11211111111, p_0_112111111111, p_1_112111111111, newtoken_0_1121111111111, eventTokentoken_0_11211111111111, outsenctkntokensharedkey_0_112111111111111, insencaskxtkntokensharedkey_0_1121111111111111, iftkntokentkntoken_0_11211111111111111, iftkntokentkntoken_1_11211111111111111, outsencokxtkntokensharedkey_0_112111111111111111, p_0_1121111111111111111, p_0_112111111111111112, p_0_1121111112] at hm; done)
  simp only [eventPoutputinputtoken_0_1111111111111111, List.mem_singleton, Action.Poutput.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨⟨u2, hu2, h2⟩, hpx, hps⟩ := p_pout_ctx hes h1
  refine ⟨σ.«x.1», ⟨u1, by omega, _, _, _, _, h1⟩, ?_⟩
  have hin := hknown u2 _ (by omega) h2
  by_cases hv : VKey es σ.«skV.1»
  · exact hin.self.2.2.2.2.2.1 _ _ _ rfl ⟨_, hps, hv⟩
  · have hok := hin.arg (hide_senc hes (ok_sess hes hl hps hv (n := 0)))
      (a := node "ok" [σ.«x.1», node "tkn" [σ.«token.1»]]) (by simp)
    exact absurd hpx (hok.self.2.2.2.2.2.2.2.1 _ _ rfl)

/-- Two `Poutput` with the same token have the same input: a token is confirmed once, for one `x`,
    and `x` identifies `p`'s step. -/
theorem unique_core {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hr : Restrictions (build es)) {t1 t2 : Nat} {i1 i2 t : Bytes}
    (h1 : ActionAt (build es) t1 (LAction.user (Action.Poutput i1 t)))
    (h2 : ActionAt (build es) t2 (LAction.user (Action.Poutput i2 t))) : i1 = i2 := by
  obtain ⟨x1, ⟨u1, -, a1, a2, a3, a4, hu1⟩, w1, -, b0, b1, b2, b3, b4, hw1⟩ := pout_core hes hl hr h1
  obtain ⟨x2, ⟨u2, -, c1, c2, c3, c4, hu2⟩, w2, -, d0, d1, d2, d3, d4, hw2⟩ := pout_core hes hl hr h2
  obtain rfl := same_State_112111111111111111_5 hes hl hw1 hw2
  have e := Option.some.inj (hw1.symm.trans hw2)
  injection e with e
  injection e with e
  injection e with e0 e1 e2 e3 e4 e5 e6
  subst e6
  obtain rfl := same_State_1111111111111111_6 hes hl hu1 hu2
  have e' := Option.some.inj (hu1.symm.trans hu2)
  injection e' with e'
  injection e' with e'
  injection e' with f0

/-- **`attested_comput`**: every `Poutput(inp, pk)` has a `Token(pk)` before. -/
theorem attested_comput_proof : attested_comput := by
  intro tr hreach hlin hr t1 inp pk hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨x, -, w, hw, a0, a1, a2, a3, a4, h⟩ := pout_core hes hl hr hi
  obtain ⟨j, hj, ha⟩ := vtok hes h
  exact ⟨j, ha, by omega⟩

/-- **`unique`**: two `Poutput` with the same token have the same input. -/
theorem unique_proof : unique := by
  rintro tr hreach hlin hr ⟨t1, t2, pk, inp, inp2, ⟨h1, h2⟩, hne⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have hl := (linear_build trace_disjoint es).1 hlin
  exact hne (unique_core hes hl hr h1 h2)

/-- **`final`**: the attacker knows `run(prog, inp)` for the licensed `prog` only after a
    `Poutput(inp, pk)` with its `Token(pk)`, and no other input has that token. -/
theorem final_proof : final := by
  intro tr hreach hlin hr t1 t2 prog inp ⟨hk, ha⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have hl := (linear_build trace_disjoint es).1 hlin
  have hprog : ProgV es prog := by
    obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes ha
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ReportRule, Init, newprog_0_, p_0_11, p_0_111, p_1_111, p_0_1111, inpkskV_0_11111, newsharedkey_0_111111, eventSessionPpkskVsharedkey_0_1111111, outaencsharedkeypkskVrepaencsharedkeypkskVlocpkskV_0_11111111, insencprgprogsharedkey_0_111111111, p_0_1111111111, p_1_1111111111, ininput_0_11111111111, insenctkntokensharedkey_0_111111111111, newx_0_1111111111111, outsencaskxtkntokensharedkey_0_11111111111111, insencokxtkntokensharedkey_0_111111111111111, eventPoutputinputtoken_0_1111111111111111, outrunproginput_0_11111111111111111, p_0_111111111111111111, p_0_112, p_1_112, vendorprog_0_1121, newskV_0_11211, eventHonestPpkskV_0_112111, outpkskV_0_1121111, inaencsharedkeypkskVsigned_0_11211111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_0_112111111, ifaencsharedkeypkskVcheckrepsignedlocpkskV_1_112111111, eventSessionVpkskVsharedkey_0_1121111111, outsencprgprogsharedkey_0_11211111111, p_0_112111111111, p_1_112111111111, newtoken_0_1121111111111, eventTokentoken_0_11211111111111, outsenctkntokensharedkey_0_112111111111111, insencaskxtkntokensharedkey_0_1121111111111111, iftkntokentkntoken_0_11211111111111111, iftkntokentkntoken_1_11211111111111111, outsencokxtkntokensharedkey_0_112111111111111111, p_0_1121111111111111111, p_0_112111111111111112, p_0_1121111112] at hm; done)
    simp only [eventAuthprog_0_1, List.mem_singleton, Action.Auth.injEq] at hm
    subst hm
    obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
    exact ⟨u1, h1⟩
  obtain ⟨pre, hpfx, rfl, hkn, -⟩ := k_origin trace_disjoint hes hk
  have hinv := knows_ok hes hl hr pre (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hkn
  rw [app_run] at hinv
  obtain ⟨j, t, hj, hpo⟩ := hinv.self.2.2.2.2.2.2.1 _ _ rfl hprog
  obtain ⟨x, -, w, hw, a0, a1, a2, a3, a4, h⟩ := pout_core hes hl hr hpo
  obtain ⟨j', hj', htok⟩ := vtok hes h
  refine ⟨j, j', t, ⟨⟨⟨htok, by omega⟩, hpo⟩, hj⟩, ?_⟩
  rintro ⟨t5, inp2, h5, hne⟩
  exact hne (unique_core hes hl hr hpo h5)


end licensing
