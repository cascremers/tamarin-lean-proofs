/-
  Design document §14 item 31, D148, D203: `attested_computation` of
  `examples/sapic/fast/feature-locations/SOC.spthy` (secure outsourced computation: a party `R` at
  the location `<'loc', pkV>` reports `aenc(shared_k, pkV)` to a verifier `V`, which then sends it
  inputs and checks the outputs under `shared_k`), on Tamarin's translation of the processes,
  without hypotheses.

  `Voutput(h)` is logged by `V` (a) as `h = <aenc(k, pk(skV)), signed>` right after its check
  `aenc(adec(cypher, skV), pk(skV)) = check_rep(signed, <'loc', pk(skV)>)` on a received
  `<cypher, signed>` (`k = adec(cypher, skV)`), and (b) as `h = senc(<prog(ip, old_i), 'output'>, k)`
  after it received that ciphertext. The proof is one invariant on the attacker's knowledge (`KU`),
  at each prefix of the trace, for every visible subterm (`SapicLocKit`):
  * a report `rep(m, <'loc', y>)` is `rep(aenc(k, y), <'loc', y>)` for a session key `k` that `R`
    generated for `y`, with `Poutput(<m, rep(m, <'loc', y>)>)` logged before (`rep` is private, and
    `ReportRule` reports only for locations with `fst(loc) ≠ 'loc'`);
  * the session key `k` of an `R` that received an honest verifier's `pk(skV)` (a secret key) and
    the verifier keys `skV` are not known; a ciphertext `senc(m, k)` under a secret key is `V`'s
    input `senc(<ip, 'input'>, k)` or has its `Poutput(senc(m, k))` before;
  * no `check_rep(…)` is stuck.
  The attacker cannot take apart `pk(…)`, `prog(…)`, `aenc(m, pk(skV))` and `senc(m, k)` under a
  secret key, so their arguments are not visible (`Hide`). So `V`'s check makes `signed` a report
  of `R`, whose key `k = adec(cypher, skV)` is secret, and (a) has its `Poutput`; in (b) the
  ciphertext is not `V`'s input (`'output' ≠ 'input'`), so it has its `Poutput`.
-/
import Distribution.examples.sapic.fast.feature_locations.SOC.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicLocKit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX Tamarin.SapicLoc
open Tamarin.Notation

namespace SOC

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
theorem app_prog (xs : List Bytes) : Tamarin.app sig "prog" xs = node "prog" xs := loc_app_node locSig (by decide) xs

/-! ## The attacker of the theory (as `SapicXAKELocProofs`) -/

-- `whole_cases` and `base_cases` (D148), proven for this theory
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

/-- `R` (at `<'loc', p>`) generated the session key `k` for `p`: its state `State_1111111(init, p, k)`
    after `new shared_k` is stored at `w`. -/
def RAt (es : List (Entry Fact Action)) (w : Nat) (k p : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_1111111 i p k)))

def RSess (es : List (Entry Fact Action)) (k p : Bytes) : Prop := ∃ w, RAt es w k p

/-- `R` received `p` as `pkV`: its state `State_11111(init, p)` is stored at `w`. -/
def PAt (es : List (Entry Fact Action)) (w : Nat) (p : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_11111 i p)))

/-- `sk` is a verifier's key: its state `State_12111(init, sk)` after `new skV` is stored at `w`. -/
def VKAt (es : List (Entry Fact Action)) (w : Nat) (sk : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_12111 i sk)))

def VKey (es : List (Entry Fact Action)) (sk : Bytes) : Prop := ∃ w, VKAt es w sk

/-- A secret session key: one that `R` generated for an honest verifier's `pk(skV)`. -/
def Secret (es : List (Entry Fact Action)) (k : Bytes) : Prop :=
  ∃ sk, RSess es k (node "pk" [sk]) ∧ VKey es sk

/-- The verifier with key `skV` passed its check on `<cypher, signed>`: its state
    `State_121111111(init, skV, cypher, signed)` is stored at `w`. -/
def VCAt (es : List (Entry Fact Action)) (w : Nat) (skV cypher signed : Bytes) : Prop :=
  ∃ i, es[w]? = some (.st (.user (Fact.State_121111111 i skV cypher signed)))

theorem rk_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2)))) : RAt es u a2 a1 := ⟨a0, h⟩
theorem rp_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111 a0 a1)))) : PAt es u a1 := ⟨a0, h⟩
theorem vk_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111 a0 a1)))) : VKAt es u a1 := ⟨a0, h⟩
theorem vc_base {es : List (Entry Fact Action)} {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111 a0 a1 a2 a3)))) : VCAt es u a1 a2 a3 := ⟨a0, h⟩

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-! ### Each process position back to where a value was set

  `rk_F`: an `R` state `F` holds the session key that `R` generated for its `pkV`; `rp_F`: `R`'s
  `pkV` was received; `vk_F`: a verifier state holds the verifier's key; `vc_F`: a verifier state
  after the check holds the checked values. Each follows the state facts back, one step each
  (the step that stored `F` consumed the previous state). -/

theorem rk_State_11111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, rk_base h1⟩

theorem rk_State_111111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_1111111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_11111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_111111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_11111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_Semistate_1111111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_1111111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ RAt es w a2 a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := rk_Semistate_1111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_11111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ RAt es w a3 a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_1111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ RAt es w a4 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_11111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ RAt es w a5 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_Let_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ RAt es w a6 a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_1111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ RAt es w a6 a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_Let_11111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rk_State_111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ RAt es w a6 a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rk_State_11111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rp_Semistate_111111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111 a0 a1)))) : ∃ w, w ≤ u ∧ PAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_Semistate_111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, rp_base h1⟩

theorem rp_State_111111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111 a0 a1)))) : ∃ w, w ≤ u ∧ PAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := rp_Semistate_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rp_State_1111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ PAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_1111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rp_State_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rp_State_11111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ PAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rp_State_1111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem rp_State_111111111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ PAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := rp_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_121111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111 a0 a1)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vk_base h1⟩

theorem vk_State_1211111 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111 a0 a1)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_1211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_12111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_12111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_1211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vk_State_121111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vk_State_12111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1211111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a2 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vc_base h1⟩

theorem vc_State_12111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a2 a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_12111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_121111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_12111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1211111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1211111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_Semistate_12111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_12111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_12111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_12111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VCAt es w a1 a3 a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_12111111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vc_Semistate_12111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_121111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ VCAt es w a2 a4 a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_12111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ VCAt es w a2 a4 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_12111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ VCAt es w a2 a4 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_12111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_121111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ VCAt es w a2 a4 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_121111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_12111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1211111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ VCAt es w a2 a4 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1211111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_121111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_12111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ VCAt es w a3 a5 a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_12111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_1211111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_Let_121111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_121111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ VCAt es w a4 a6 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_121111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_12111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_121111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ VCAt es w a4 a6 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_121111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_Let_121111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vc_State_1211111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ VCAt es w a4 a6 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1211111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vc_State_121111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩


end Chains

/-! ## The invariant -/

/-- What the attacker cannot take apart: `pk(…)` and `prog(…)` (no equation does), `aenc(m, pk(sk))`
    for a verifier's key `sk`, `senc(m, k)` for a secret session key `k`. -/
def Hide (es : List (Entry Fact Action)) (f : String) (args : List Bytes) : Prop :=
  f = "pk" ∨ f = "prog" ∨ (f = "aenc" ∧ ∃ m sk, args = [m, node "pk" [sk]] ∧ VKey es sk) ∨
    (f = "senc" ∧ ∃ m k, args = [m, k] ∧ Secret es k)

/-- `Poutput(h)` is logged before position `n`. -/
def PoutAt (es : List (Entry Fact Action)) (n : Nat) (h : Bytes) : Prop :=
  ∃ j, j < n ∧ ActionAt (build es) j (LAction.user (Action.Poutput h))

/-- The property of a visible subterm `s` of what the attacker knows at a prefix of length `n`. -/
def Ok (es : List (Entry Fact Action)) (n : Nat) (s : Bytes) : Prop :=
  ¬ VKey es s ∧ ¬ Secret es s ∧
  (∀ m y, s = node "rep" [m, node "pair" [pub "loc", y]] →
    ∃ k, m = node "aenc" [k, y] ∧ RSess es k y ∧ PoutAt es n (node "pair" [m, s])) ∧
  (∀ m k, s = node "senc" [m, k] → Secret es k →
    (∃ ip, m = node "pair" [ip, pub "input"]) ∨ PoutAt es n s) ∧
  (∀ args, s ≠ node "check_rep" args)

abbrev Inv (es : List (Entry Fact Action)) (n : Nat) : Bytes → Prop := VisInv (Hide es) (Ok es n)

theorem PoutAt.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {h : Bytes}
    (hp : PoutAt es n h) : PoutAt es n' h :=
  let ⟨j, hj, ha⟩ := hp; ⟨j, by omega, ha⟩

theorem Ok.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {s : Bytes} (h : Ok es n s) :
    Ok es n' s :=
  ⟨h.1, h.2.1, fun m y hm => let ⟨k, hk, hr, hp⟩ := h.2.2.1 m y hm; ⟨k, hk, hr, hp.mono hn⟩,
   fun m k hm hk => (h.2.2.2.1 m k hm hk).imp id (fun hp => hp.mono hn), h.2.2.2.2⟩

theorem hide_pair {es : List (Entry Fact Action)} (x y : Bytes) : ¬ Hide es "pair" [x, y] := by
  simp [Hide]

theorem hide_rep {es : List (Entry Fact Action)} (m y : Bytes) : ¬ Hide es "rep" [m, y] := by
  simp [Hide]

section Atoms

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

theorem vkey_fresh {sk : Bytes} (h : VKey es sk) :
    ∃ q σ hs, StepAt rules es q newskV_0_1211 σ hs ∧ sk = freshValue (q.length + 0) 32 := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, e⟩ := origin_State_12111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newskV_0_1211.«skV.1»]; exact freshVec_get _ _ 0 (by decide)

theorem rsess_fresh {k p : Bytes} (h : RSess es k p) :
    ∃ q σ hs, StepAt rules es q newsharedk_0_111111 σ hs ∧ k = freshValue (q.length + 0) 32 ∧
      σ.«pkV.1» = p := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, e1, e2⟩ := origin_State_1111111 hes hw
  refine ⟨q, σ, hs, hst, ?_, e1⟩
  rw [← e2]; dsimp only [newsharedk_0_111111.«shared_k.1»]; exact freshVec_get _ _ 0 (by decide)

/-- `R`'s session key determines the `pkV` it was generated for. -/
theorem rsess_unique (hl : LinearE es) {k p p' : Bytes} (h : RSess es k p) (h' : RSess es k p') :
    p = p' := by
  obtain ⟨w, i, hw⟩ := h
  obtain ⟨w', i', hw'⟩ := h'
  obtain rfl := same_State_1111111_2 hes hl hw hw'
  rw [hw] at hw'
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.State_1111111.injEq] at hw'
  exact hw'.2.1

theorem vkey_node {f : String} {args : List Bytes} : ¬ VKey es (node f args) := fun h => by
  obtain ⟨q, σ, hs, -, he⟩ := vkey_fresh hes h
  exact node_ne_fresh bytes_disjoint _ _ _ _ he

theorem secret_node {f : String} {args : List Bytes} : ¬ Secret es (node f args) := fun ⟨_, h, _⟩ => by
  obtain ⟨q, σ, hs, -, he, -⟩ := rsess_fresh hes h
  exact node_ne_fresh bytes_disjoint _ _ _ _ he

/-- A fresh value of a step of another rule than `new skV` is no verifier key. -/
theorem vkey_fresh_ne {q : List (Entry Fact Action)} {r : Rule Fact Action} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es q r σ hs) {i : Nat} (hi : i < r.nFresh) (hne : r.name ≠ newskV_0_1211.name) :
    ¬ VKey es (freshValue (q.length + i) 32) := fun h => by
  obtain ⟨q', σ', hs', hst', he⟩ := vkey_fresh hes h
  exact hst.fresh_ne rule_names_nodup hst' hi (by decide) hne he

/-- An attacker's random value is no verifier key and no session key. -/
theorem vkey_rand {pre' : List (Entry Fact Action)} {s : Nat}
    (hp : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) : ¬ VKey es (freshValue pre'.length s) :=
  fun h => by
  obtain ⟨q, σ, hs, hst, he⟩ := vkey_fresh hes h
  exact hst.fresh_ne_rand (i := 0) (by decide) hp he.symm

theorem secret_rand {pre' : List (Entry Fact Action)} {s : Nat}
    (hp : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) : ¬ Secret es (freshValue pre'.length s) :=
  fun ⟨_, h, _⟩ => by
  obtain ⟨q, σ, hs, hst, he, -⟩ := rsess_fresh hes h
  exact hst.fresh_ne_rand (i := 0) (by decide) hp he.symm

theorem ok_atom {n : Nat} {b : Bytes} (hb : b.view? AppF = none) (h1 : ¬ VKey es b) (h2 : ¬ Secret es b) :
    Ok es n b :=
  ⟨h1, h2, fun m y hm => (by rw [hm, node_view] at hb; cases hb), fun m k hm => (by rw [hm, node_view] at hb; cases hb),
   fun args hm => (by rw [hm, node_view] at hb; cases hb)⟩

theorem ok_lit {n : Nat} (l : ByteArray) : Ok es n (Literal.literalToBytes l) :=
  ok_atom hes (bytes_disjoint.app_lit l)
    (fun h => by obtain ⟨q, σ, hs, -, he⟩ := vkey_fresh hes h; exact lit_ne_fresh bytes_disjoint _ _ _ he)
    (fun ⟨_, h, _⟩ => by obtain ⟨q, σ, hs, -, he, -⟩ := rsess_fresh hes h; exact lit_ne_fresh bytes_disjoint _ _ _ he)

/-- A node other than a report, an encryption under a secret key and `check_rep(…)`. -/
theorem ok_node {n : Nat} {f : String} {args : List Bytes} (hf : f ≠ "rep") (hc : f ≠ "check_rep")
    (hs : ∀ m k, node f args = node "senc" [m, k] → ¬ Secret es k) : Ok es n (node f args) :=
  ⟨vkey_node hes, secret_node hes, fun m y hm => absurd (node_inj hm).1 hf,
   fun m k hm hk => absurd hk (hs m k hm), fun args' he => absurd (node_inj he).1 hc⟩

/-- An encryption under a key that is secret only if its `Poutput` is logged. -/
theorem ok_senc {n : Nat} {m k : Bytes}
    (h : Secret es k → (∃ ip, m = node "pair" [ip, pub "input"]) ∨ PoutAt es n (node "senc" [m, k])) :
    Ok es n (node "senc" [m, k]) := by
  refine ⟨vkey_node hes, secret_node hes, fun m' y hm => absurd (node_inj hm).1 (by decide),
    fun m' k' hm hk => ?_, fun args' he => absurd (node_inj he).1 (by decide)⟩
  obtain ⟨-, he⟩ := node_inj hm
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact h hk

/-- A report for a location whose first component is not `'loc'` (by `ReportRule`). -/
theorem ok_report {n : Nat} {x l : Bytes} (hl : Tamarin.app sig "fst" [l] ≠ pub "loc") :
    Ok es n (node "rep" [x, l]) :=
  ⟨vkey_node hes, secret_node hes, fun m y hm => by
    obtain ⟨-, he⟩ := node_inj hm
    simp only [List.cons.injEq, and_true] at he
    rw [he.2, loc_app_fst locSig] at hl
    exact absurd rfl hl,
   fun m k hm => absurd (node_inj hm).1 (by decide), fun args he => absurd (node_inj he).1 (by decide)⟩

theorem hide_aenc {n : Nat} {m k : Bytes} (hk : Ok es n k) : ¬ Hide es "aenc" [m, node "pk" [k]] := by
  rintro (h | h | ⟨-, m', sk, he, hv⟩ | ⟨h, -⟩)
  · simp at h
  · simp at h
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨-, he⟩ := he
    obtain ⟨-, he⟩ := node_inj he
    simp only [List.cons.injEq, and_true] at he
    exact hk.1 (by rw [he]; exact hv)
  · simp at h

theorem hide_senc {n : Nat} {m k : Bytes} (hk : Ok es n k) : ¬ Hide es "senc" [m, k] := by
  rintro (h | h | ⟨h, -⟩ | ⟨-, m', k', he, hv⟩)
  · simp at h
  · simp at h
  · simp at h
  · simp only [List.cons.injEq, and_true] at he
    obtain ⟨-, rfl⟩ := he
    exact hk.2.1 hv

end Atoms

/-! ## The contexts of the outputs and checks -/

section Ctx

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- `R` before its output `<aenc(k, p), rep(aenc(k, p), <'loc', p>)>`: it logged `Poutput` of it
    before, generated `k` for `p`, and received `p`. -/
theorem r_out1_ctx {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2)))) :
    (∃ j, j < u ∧ ActionAt (build es) j (LAction.user (Action.Poutput
      (node "pair" [node "aenc" [a2, a1], node "rep" [node "aenc" [a2, a1], node "pair" [pub "loc", a1]]])))) ∧
    RSess es a2 a1 ∧ (∃ u', u' < u ∧ es[u']? = some (.st (.In a1))) := by
  have hrk := rk_State_111111111 hes h
  have hrp := rp_State_111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  refine ⟨⟨p.length + eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111.nFresh, by omega, ?_⟩,
    let ⟨w, _, hw⟩ := hrk; ⟨w, hw⟩, ?_⟩
  · have := act_of_step trace_disjoint hst (a := Action.Poutput ⟪aenc(σ.«shared_k.1», σ.«pkV.1»),
      rep(aenc(σ.«shared_k.1», σ.«pkV.1»), ⟪pub "loc", σ.«pkV.1»⟫)⟫)
      (by simp [eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111])
    simpa only [Tamarin.tuple, app_pair, app_aenc, app_rep] using this
  · obtain ⟨w, hw, i, hpw⟩ := hrp
    obtain ⟨q, σ', hs', hst', hq, rfl, e⟩ := origin_State_11111 hes hpw
    obtain ⟨u2, hu2, h2, -⟩ := prem1_linear hst' rfl
    exact ⟨u2, by omega, e ▸ h2⟩

/-- `R` before its output `senc(<prog(ip, old_i), 'output'>, k)`: it logged `Poutput` of it before,
    and generated `k` for its `pkV`. -/
theorem r_out2_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) :
    (∃ j, j < u ∧ ActionAt (build es) j (LAction.user (Action.Poutput
      (node "senc" [node "pair" [node "prog" [a3, a4], pub "output"], a6])))) ∧ RSess es a6 a5 := by
  have hrk := rk_State_111111111111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111 hes h
  refine ⟨⟨p.length + eventPoutputsencprogipoldioutputsharedk_0_11111111111111111.nFresh, by omega, ?_⟩,
    let ⟨w, _, hw⟩ := hrk; ⟨w, hw⟩⟩
  have := act_of_step trace_disjoint hst (a := Action.Poutput senc(⟪prog(σ.«ip.1», σ.«old_i.1»), pub "output"⟫,
    σ.«shared_k.1»)) (by simp [eventPoutputsencprogipoldioutputsharedk_0_11111111111111111])
  simpa only [Tamarin.tuple, app_pair, app_senc, app_prog] using this

/-- **A verifier that passed its check holds a secret session key** `adec(cypher, skV)`, and the
    `Poutput(<aenc(adec(cypher, skV), pk(skV)), signed>)` was logged before the attacker sent
    `<cypher, signed>` (given the invariant for what it received before the check). -/
theorem vc_secret (hl : LinearE es) (hr : Restrictions (build es)) {n w : Nat} {skV cypher signed : Bytes}
    (hw : VCAt es w skV cypher signed)
    (hknown : ∀ u m, u < w → es[u]? = some (.st (.In m)) → Inv es n m) :
    Secret es (Tamarin.app sig "adec" [cypher, skV]) ∧
    PoutAt es n (node "pair" [node "aenc" [Tamarin.app sig "adec" [cypher, skV], node "pk" [skV]], signed]) := by
  obtain ⟨i, hw⟩ := hw
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_121111111 hes hw
  have heq := hr.2.2.2.1 _ _ _ (act_of_step trace_disjoint hst
    (a := Action.Pred_Eq aenc(adec(σ.«cypher.2», σ.«skV.1»), pk(σ.«skV.1»))
      (check_rep(σ.«signed.2», ⟪pub "loc", pk(σ.«skV.1»)⟫)))
    (by simp [ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_0_12111111]))
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst rfl
  have hvk := vk_State_12111111 hes h2
  obtain ⟨q, σ', hs', hst', hq, e0, e1, e2, e3⟩ := origin_State_12111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst' rfl
  have hin := hknown u3 _ (by omega) h3
  rw [e2, e3] at hin
  simp only [Tamarin.tuple, app_pair] at hin
  have hsg := (hin.arg (hide_pair _ _) (a := σ.«signed.2») (by simp)).self
  simp only [Tamarin.tuple, app_pair, app_aenc, app_pk] at heq
  rcases loc_app_check_rep locSig σ.«signed.2» (node "pair" [pub "loc", node "pk" [σ.«skV.1»]]) with hc | ⟨m, hrep, he⟩
  · rw [hc] at heq; exact absurd (node_inj heq).1 (by decide)
  · rw [he] at heq
    obtain ⟨k, hk, hrs, hpo⟩ := hsg.2.2.1 m _ hrep
    rw [← heq] at hk
    obtain ⟨-, hk⟩ := node_inj hk
    simp only [List.cons.injEq, and_true] at hk
    obtain ⟨w', -, hv⟩ := hvk
    refine ⟨⟨σ.«skV.1», by rw [hk]; exact hrs, ⟨w', hv⟩⟩, ?_⟩
    rw [hrep, ← heq] at hpo
    rw [hrep, ← heq]; exact hpo

/-- `let <pr, 'output'> = …`: the `Let_` fact that the step consumed. -/
theorem v_let1 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.user
      (Fact.Let_121111111111111111111 (node "pair" [a3, pub "output"]) a0 a1 a2 a4 a5 a6 a7 a8 a9))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_121111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  refine ⟨u1, by omega, ?_⟩
  simpa only [Tamarin.tuple, app_pair] using h1

/-- The `Let_` fact holds `sdec(cypher2, adec(cypher, skV))`. -/
theorem v_let0 {u : Nat} {x a0 a1 a2 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_121111111111111111111 x a0 a1 a2 a4 a5 a6 a7 a8 a9)))) :
    x = Tamarin.app sig "sdec" [a0, Tamarin.app sig "adec" [a6, a4]] ∧
    ∃ u', u' < u ∧ es[u']? = some (.st (.user (Fact.State_12111111111111111111 a0 a1 a2 a4 a5 a6 a7 a8 a9))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_Let_121111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨rfl, u1, by omega, h1⟩

/-- `in(cypher2)`: the message it received. -/
theorem v_in2 {u : Nat} {a0 a1 a2 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_12111111111111111111 a0 a1 a2 a4 a5 a6 a7 a8 a9)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.In a0)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_12111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem1_linear hst rfl
  exact ⟨u1, by omega, h1⟩

/-- The verifier after `if pr = prog(ip, old_i)`: `pr = prog(ip, old_i)`, it received a `c` with
    `sdec(c, adec(cypher, skV)) = <pr, 'output'>`, and passed its check on `<cypher, signed>` before. -/
theorem v_out2_ctx (hr : Restrictions (build es)) {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1211111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) :
    a3 = node "prog" [a7, a8] ∧
    (∃ c u', u' < u ∧ es[u']? = some (.st (.In c)) ∧
      node "pair" [a3, pub "output"] = Tamarin.app sig "sdec" [c, Tamarin.app sig "adec" [a6, a4]]) ∧
    ∃ w, w ≤ u ∧ VCAt es w a4 a6 a9 := by
  have hvc := vc_State_1211111111111111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_1211111111111111111111 hes h
  have heq := hr.2.2.2.1 _ _ _ (act_of_step trace_disjoint hst
    (a := Action.Pred_Eq σ.«pr.1» (prog(σ.«ip.2», σ.«old_i.2»)))
    (by simp [ifprprogipoldi_0_121111111111111111111]))
  rw [app_prog] at heq
  refine ⟨heq, ?_, hvc⟩
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst rfl
  obtain ⟨u3, hu3, h3⟩ := v_let1 hes h2
  obtain ⟨hx, u4, hu4, h4⟩ := v_let0 hes h3
  obtain ⟨u5, hu5, h5⟩ := v_in2 hes h4
  exact ⟨_, u5, by omega, h5, hx⟩

end Ctx

/-! ## The attacker's knowledge -/

/-- **What the attacker knows at every prefix `pre` of a trace has the invariant**, with its `Poutput`
    events before the end of `pre`. -/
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
  refine Bytes.AttackerKnows.induction (Inv es pre.length) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact visInv_atom (bytes_disjoint.app_lit l) (ok_lit hes l)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · refine visInv_app locSig (fun f' args' hf hc' hargs' => ok_node hes hf hc' (fun m k he hk => ?_))
          hide_pair hide_rep (fun m k hk => hide_aenc hes hk.self) (fun m k hk => hide_senc hes hk.self) hc hargs
        obtain ⟨-, rfl⟩ := node_inj he
        exact (hargs' k (by simp)).self.2.1 hk
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨n, hn, hnet⟩ := net_of_base hp hx
    rcases net_origin hes hnet with ⟨pre', s, hpfx, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, ho', hpos⟩
    · exact visInv_atom (bytes_disjoint.app_rnd _ _)
        (ok_atom hes (bytes_disjoint.app_rnd _ _) (vkey_rand hes hpfx) (secret_rand hes hpfx))
    · subst ho'
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, newinit_0_, p_0_1, p_0_11, p_1_11, Rinit_0_111, inpkV_0_1111, p_0_11111, p_1_11111, newsharedk_0_111111, eventSessionPpkVsharedk_0_1111111, eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111, newstoreP_0_1111111111, insertstorePinit_0_11111111111, p_0_111111111111, p_1_111111111111, lockstoreP_0_1111111111111, lookupstorePasoldi_0_11111111111111, lookupstorePasoldi_1_11111111111111, incypher_0_111111111111111, letipinputsdeccyphersharedk_0_1111111111111111, letipinputsdeccyphersharedk_1_1111111111111111, eventPoutputsencprogipoldioutputsharedk_0_11111111111111111, insertstorePipoldi_0_1111111111111111111, unlockstoreP_0_11111111111111111111, p_0_111111111111111111111, p_0_111111111111112, p_0_12, p_1_12, Vinit_0_121, newskV_0_1211, eventHonestPpkskV_0_12111, incyphersigned_0_1211111, ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_0_12111111, ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_1_12111111, eventVoutputaencadeccypherskVpkskVsigned_0_121111111, eventSessionVpkskVadeccypherskV_0_1211111111, newstoreV_0_12111111111, insertstoreVinit_0_121111111111, p_0_1211111111111, p_1_1211111111111, lockstoreV_0_12111111111111, lookupstoreVasoldi_0_121111111111111, lookupstoreVasoldi_1_121111111111111, newip_0_1211111111111111, eventInputsencipadeccypherskV_0_12111111111111111, incypher_0_1211111111111111111, letproutputsdeccypheradeccypherskV_0_12111111111111111111, letproutputsdeccypheradeccypherskV_1_12111111111111111111, ifprprogipoldi_0_121111111111111111111, ifprprogipoldi_1_121111111111111111111, eventVoutputsencprogipoldioutputadeccypherskV_0_1211111111111111111111, insertstoreVipoldi_0_12111111111111111111111, unlockstoreV_0_121111111111111111111111, p_0_1211111111111111111111111, p_0_1211111111111111111112, p_0_1211111111111112, p_0_121111112] at ho; done)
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
      · -- `R` outputs `<aenc(k, pkV), rep(aenc(k, pkV), <'loc', pkV>)>`
        simp only [outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨⟨j, hj, hpo⟩, hrs, ⟨ui, hui, hin⟩⟩ := r_out1_ctx hes h1
        have hpk : Inv es pre.length σ.«pkV.1» := known_in (by omega) hin
        have hk : ¬ Hide es "aenc" [σ.«shared_k.1», σ.«pkV.1»] → Inv es pre.length σ.«shared_k.1» := by
          intro hH
          obtain ⟨q, σq, hsq, hstq, hkq, -⟩ := rsess_fresh hes hrs
          rw [hkq]
          refine visInv_atom (bytes_disjoint.app_rnd _ _) (ok_atom hes (bytes_disjoint.app_rnd _ _)
            (vkey_fresh_ne hes hstq (by decide) (by decide)) ?_)
          rintro ⟨sk, hs', hv⟩
          rw [← hkq] at hs'
          have := rsess_unique hes hl hrs hs'
          exact hH (Or.inr (Or.inr (Or.inl ⟨rfl, σ.«shared_k.1», sk, by rw [this], hv⟩)))
        have haenc : Inv es pre.length (node "aenc" [σ.«shared_k.1», σ.«pkV.1»]) := by
          refine visInv_node (ok_node hes (by decide) (by decide)
            (fun m k he => absurd (node_inj he).1 (by decide))) (fun hH a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hk hH
          · exact hpk
        simp only [outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111, List.getElem_cons_zero, Tamarin.tuple,
          app_pair, app_rep, app_aenc]
        refine visInv_node (ok_node hes (by decide) (by decide) (fun m k he => absurd (node_inj he).1 (by decide)))
          (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact haenc
        · refine visInv_node ⟨vkey_node hes, secret_node hes, fun m y hm => ?_,
            fun m k hm => absurd (node_inj hm).1 (by decide), fun args he => absurd (node_inj he).1 (by decide)⟩
            (fun _ a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true] at hargs
            obtain ⟨-, hy⟩ := node_inj hargs.2
            simp only [List.cons.injEq, and_true, true_and] at hy
            subst hy
            exact ⟨σ.«shared_k.1», hargs.1.symm, hrs, j, by omega, by rw [← hargs.1]; exact hpo⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact haenc
            · refine visInv_node (ok_node hes (by decide) (by decide)
                (fun m k he => absurd (node_inj he).1 (by decide))) (fun _ a ha => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact visInv_atom (bytes_disjoint.app_lit _) (ok_lit hes _)
              · exact hpk
      · -- `R` outputs `senc(<prog(ip, old_i), 'output'>, k)` after its `Poutput`
        simp only [outsencprogipoldioutputsharedk_0_111111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencprogipoldioutputsharedk_0_111111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨⟨j, hj, hpo⟩, hrs⟩ := r_out2_ctx hes h1
        simp only [outsencprogipoldioutputsharedk_0_111111111111111111, List.getElem_cons_zero, Tamarin.tuple,
          app_pair, app_senc, app_prog]
        refine visInv_node (ok_senc hes (fun _ => .inr ⟨j, by omega, hpo⟩)) (fun hH a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · refine visInv_node (ok_node hes (by decide) (by decide)
            (fun m k he => absurd (node_inj he).1 (by decide))) (fun _ a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact visInv_node (ok_node hes (by decide) (by decide)
              (fun m k he => absurd (node_inj he).1 (by decide))) (fun hH' => absurd (Or.inr (Or.inl rfl)) hH')
          · exact visInv_atom (bytes_disjoint.app_lit _) (ok_lit hes _)
        · -- the key is not secret (or the arguments are hidden): a fresh value of `R`
          obtain ⟨q, σq, hsq, hstq, hkq, -⟩ := rsess_fresh hes hrs
          refine visInv_atom (by rw [hkq]; exact bytes_disjoint.app_rnd _ _) (ok_atom hes
            (by rw [hkq]; exact bytes_disjoint.app_rnd _ _)
            (by rw [hkq]; exact vkey_fresh_ne hes hstq (by decide) (by decide)) (fun hs' => hH ?_))
          exact Or.inr (Or.inr (Or.inr ⟨rfl, _, _, rfl, hs'⟩))
      · -- the verifier outputs `pk(skV)`, whose argument is hidden
        simp only [outpkskV_0_121111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        simp only [outpkskV_0_121111, List.getElem_cons_zero, app_pk]
        exact visInv_node (ok_node hes (by decide) (by decide) (fun m k he => absurd (node_inj he).1 (by decide)))
          (fun hH => absurd (Or.inl rfl) hH)
      · -- the verifier outputs `senc(<ip, 'input'>, adec(cypher, skV))` under its secret session key
        simp only [outsencipinputadeccypherskV_0_121111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencipinputadeccypherskV_0_121111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vc_State_121111111111111111 hes h1
        obtain ⟨hsec, -⟩ := vc_secret hes hl hr hvc (fun u m hu hm => known_in (by omega) hm)
        simp only [outsencipinputadeccypherskV_0_121111111111111111, List.getElem_cons_zero, Tamarin.tuple,
          app_pair, app_senc]
        exact visInv_node (ok_senc hes (fun _ => .inl ⟨_, rfl⟩))
          (fun hH => absurd (Or.inr (Or.inr (Or.inr ⟨rfl, _, _, rfl, hsec⟩))) hH)

/-! ## The lemma -/

/-- **`attested_computation`**: every `Voutput(h)` has a `Poutput(h)` before. -/
theorem attested_computation_proof : attested_computation := by
  intro tr hreach hlin hr t1 x hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have hl := (linear_build trace_disjoint es).1 hlin
  have hknown : ∀ u m, u < t1 → es[u]? = some (.st (.In m)) → Inv es t1 m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact (knows_ok hes hl hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk').mono
      (fun s hs => hs.mono (by omega))
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newinit_0_, p_0_1, p_0_11, p_1_11, Rinit_0_111, inpkV_0_1111, p_0_11111, p_1_11111, newsharedk_0_111111, eventSessionPpkVsharedk_0_1111111, eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111, outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111, newstoreP_0_1111111111, insertstorePinit_0_11111111111, p_0_111111111111, p_1_111111111111, lockstoreP_0_1111111111111, lookupstorePasoldi_0_11111111111111, lookupstorePasoldi_1_11111111111111, incypher_0_111111111111111, letipinputsdeccyphersharedk_0_1111111111111111, letipinputsdeccyphersharedk_1_1111111111111111, eventPoutputsencprogipoldioutputsharedk_0_11111111111111111, outsencprogipoldioutputsharedk_0_111111111111111111, insertstorePipoldi_0_1111111111111111111, unlockstoreP_0_11111111111111111111, p_0_111111111111111111111, p_0_111111111111112, p_0_12, p_1_12, Vinit_0_121, newskV_0_1211, eventHonestPpkskV_0_12111, outpkskV_0_121111, incyphersigned_0_1211111, ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_0_12111111, ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_1_12111111, eventSessionVpkskVadeccypherskV_0_1211111111, newstoreV_0_12111111111, insertstoreVinit_0_121111111111, p_0_1211111111111, p_1_1211111111111, lockstoreV_0_12111111111111, lookupstoreVasoldi_0_121111111111111, lookupstoreVasoldi_1_121111111111111, newip_0_1211111111111111, eventInputsencipadeccypherskV_0_12111111111111111, outsencipinputadeccypherskV_0_121111111111111111, incypher_0_1211111111111111111, letproutputsdeccypheradeccypherskV_0_12111111111111111111, letproutputsdeccypheradeccypherskV_1_12111111111111111111, ifprprogipoldi_0_121111111111111111111, ifprprogipoldi_1_121111111111111111111, insertstoreVipoldi_0_12111111111111111111111, unlockstoreV_0_121111111111111111111111, p_0_1211111111111111111111111, p_0_1211111111111111111112, p_0_1211111111111112, p_0_121111112] at hm; done)
  · -- (a) right after the check
    simp only [eventVoutputaencadeccypherskVpkskVsigned_0_121111111, List.mem_singleton,
      Action.Voutput.injEq] at hm
    subst hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨-, j, hj, ha⟩ := vc_secret hes hl hr ⟨_, h1⟩ (fun u m hu hm => hknown u m (by omega) hm)
    refine ⟨j, ?_, hj⟩
    simpa only [Tamarin.tuple, app_pair, app_aenc, app_pk] using ha
  · -- (b) after `if pr = prog(ip, old_i)` on a received `senc(<pr, 'output'>, adec(cypher, skV))`
    simp only [eventVoutputsencprogipoldioutputadeccypherskV_0_1211111111111111111111, List.mem_singleton,
      Action.Voutput.injEq] at hm
    subst hm
    obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
    obtain ⟨hpr, ⟨c, u2, hu2, h2, hc⟩, w, hw, hvc⟩ := v_out2_ctx hes hr h1
    obtain ⟨hsec, -⟩ := vc_secret hes hl hr hvc (fun u m hu hm => hknown u m (by omega) hm)
    have hin := (hknown u2 c (by omega) h2).self
    rcases loc_app_sdec locSig c (Tamarin.app sig "adec" [σ.«cypher.2», σ.«skV.1»]) with hs' | ⟨m, rfl, he⟩
    · rw [hs'] at hc; exact absurd (node_inj hc).1 (by decide)
    · rw [he] at hc
      subst hc
      rcases hin.2.2.2.1 _ _ rfl hsec with ⟨ip, hip⟩ | ⟨j, hj, ha⟩
      · obtain ⟨-, hip⟩ := node_inj hip
        simp only [List.cons.injEq, and_true] at hip
        exact absurd (pub_inj hip.2) (by decide)
      · refine ⟨j, ?_, hj⟩
        rw [hpr] at ha
        simpa only [Tamarin.tuple, app_pair, app_senc, app_prog] using ha

end SOC
