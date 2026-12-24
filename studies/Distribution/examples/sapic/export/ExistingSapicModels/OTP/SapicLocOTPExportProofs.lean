/-
  Design document §14 item 31, D148, D203: `key_ex` of
  `examples/sapic/export/ExistingSapicModels/OTP.spthy` (the one-time-password protocol with the
  destructor builtins `dest-pairing`, `dest-asymmetric-encryption` and `dest-symmetric-encryption`),
  on Tamarin's translation of the processes, without hypotheses.

  As `Distribution/examples/sapic/fast/feature_locations/OTP/SapicLocOTPProofs.lean` (the copy in `feature-locations`): every subterm of what the
  attacker knows at a prefix of the trace satisfies `RepOk` (a report `rep(m, 'loc')` is
  `rep(aenc(k, p), 'loc')` with `SessionP(p, k)` before the end of the prefix; no `check_rep(…)` is
  stuck). The destructors are translated into `let` patterns (`let shared_k = adec(cypher, skV)`
  matches `<cypher, skV>` against `<aenc(x, pk(y)), y>`), so the server's `shared_k`, `kOTP` and
  `challenge` are subterms of received values (`Der`). `SessionV(pk(skV), shared_k)` follows the
  check `aenc(shared_k, pk(skV)) = check_rep(signed, 'loc')`, whose `signed` is taken apart from the
  received `share`: so `signed = rep(aenc(shared_k, pk(skV)), 'loc')` with `SessionP(pk(skV),
  shared_k)` before.
-/
import Distribution.examples.sapic.export.ExistingSapicModels.OTP.Theory
import Distribution.examples.sapic.export.ExistingSapicModels.OTP.SapicXOTPExportProofs
import Distribution.examples.sapic.Shared.SapicXKit
import Distribution.examples.sapic.Shared.SapicLocKit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX
open Tamarin.Notation

namespace OTP

namespace KeyEx

/-! ## Terms -/

theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩,
      ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩,
      ⟨.app "dcde" [.app "cde" [.var 0]], .var 0⟩,
      ⟨.app "dscode" [.app "scode" [.var 0]], .var 0⟩,
      ⟨.app "dshared" [.app "shared" [.var 0]], .var 0⟩,
      ⟨.app "dsko" [.app "sko" [.var 0]], .var 0⟩,
      ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl

/-- The equations: pairs, `adec`, `sdec`, the reports' `check_rep` and `get_rep`, and the user's
    `dcde(cde(m)) = m`, `dscode(scode(m)) = m`, `dshared(shared(m)) = m`, `dsko(sko(m)) = m`. -/
theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ ∨
    r = ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩ ∨
    r = ⟨.app "dcde" [.app "cde" [.var 0]], .var 0⟩ ∨
    r = ⟨.app "dscode" [.app "scode" [.var 0]], .var 0⟩ ∨
    r = ⟨.app "dshared" [.app "shared" [.var 0]], .var 0⟩ ∨
    r = ⟨.app "dsko" [.app "sko" [.var 0]], .var 0⟩ ∨
    r = ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩ := by
  rw [sig_rules_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- `f(args)` is a node, or an equation rewrites it. -/
theorem app_cases (f : String) (args : List Bytes) :
    (sig.reduces f args = false ∧ Tamarin.app sig f args = node f args) ∨
    (∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args)) := by
  unfold Tamarin.app Semantics.Signature.reduces
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => left; simp [sig_ac]
  | some b =>
    right
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact ⟨r, hr, hrw⟩

/-- No roles are needed here; `rewrite_transp2k` and `rewrite_transp2` are stated in a section with
    an `AppRoles` instance. -/
local instance : AppRoles := { role := fun _ => none }

theorem root_ne {r : Semantics.RRule} {g f : String} {ps : List Semantics.EquationTerm} {args : List Bytes} {b : Bytes}
    (hl : r.lhs = .app g ps) (h : r.rewrite? f args = some b) (hne : g ≠ f) : False :=
  hne (rewrite_root hl h)

/-- `check_rep(r, l)` reduces exactly for a report `r = rep(m, l)`, to `m`; otherwise it is stuck. -/
theorem app_check_rep (r l : Bytes) :
    Tamarin.app sig "check_rep" [r, l] = node "check_rep" [r, l] ∨
    (∃ m, r = node "rep" [m, l] ∧ Tamarin.app sig "check_rep" [r, l] = m) := by
  rcases app_cases "check_rep" [r, l] with h | ⟨q, hq, hrw⟩
  · exact .inl h.2
  · right
    rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw (by decide)).elim)
    obtain ⟨m, y, he, hb⟩ := rewrite_transp2k hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, rfl, hb⟩

/-- A symbol without an equation at its root builds a node. -/
theorem app_node' {f : String}
    (hf : f ∉ ["fst", "snd", "adec", "check_rep", "dcde", "dscode", "dshared", "dsko", "get_rep", "sdec"])
    (xs : List Bytes) : Tamarin.app sig f xs = node f xs := by
  rcases app_cases f xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · exfalso
    rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; subst this; simp at hf

theorem app_rep (xs : List Bytes) : Tamarin.app sig "rep" xs = node "rep" xs := app_node' (by decide) xs
theorem app_aenc (xs : List Bytes) : Tamarin.app sig "aenc" xs = node "aenc" xs := app_node' (by decide) xs
theorem app_pk (xs : List Bytes) : Tamarin.app sig "pk" xs = node "pk" xs := app_node' (by decide) xs
theorem app_shared (xs : List Bytes) : Tamarin.app sig "shared" xs = node "shared" xs := app_node' (by decide) xs
theorem app_senc (xs : List Bytes) : Tamarin.app sig "senc" xs = node "senc" xs := app_node' (by decide) xs

theorem rep_priv (n : Nat) : sig.isPublic "rep" n = false := by
  have h : ∀ s ∈ sig.funs, s.name = "rep" → s.priv = true := by with_unfolding_all decide
  simp only [Semantics.Signature.isPublic, List.any_eq_false]
  intro s hs
  by_cases hn : s.name = "rep"
  · simp [h s hs hn]
  · simp [hn]

theorem union_priv (n : Nat) : sig.isPublic "union" n = false := by
  have h : ∀ s ∈ sig.funs, s.name ≠ "union" := by with_unfolding_all decide
  simp only [Semantics.Signature.isPublic, List.any_eq_false]
  intro s hs
  simp [h s hs]

theorem check_rep_destr : sig.destructors.contains "check_rep" = true := by with_unfolding_all decide

/-! ## The invariant -/

/-- A report `rep(m, 'loc')` is `rep(aenc(k, p), 'loc')` with `SessionP(p, k)` logged before position
    `n`, and no destructor `check_rep` is stuck. -/
def RepOk (es : List (Entry Fact Action)) (n : Nat) (s : Bytes) : Prop :=
  (∀ m, s = node "rep" [m, pub "loc"] →
    ∃ k p, m = node "aenc" [k, p] ∧ ∃ j, j < n ∧ ActionAt (build es) j (LAction.user (Action.SessionP p k))) ∧
  (∀ args, s ≠ node "check_rep" args)

theorem RepOk.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {s : Bytes} (h : RepOk es n s) :
    RepOk es n' s :=
  ⟨fun m hm => let ⟨k, p, hk, j, hj, ha⟩ := h.1 m hm; ⟨k, p, hk, j, by omega, ha⟩, h.2⟩

theorem repOk_atom {es : List (Entry Fact Action)} {n : Nat} {b : Bytes} (hb : b.view? AppF = none) :
    AllSub (RepOk es n) b :=
  allSub_atom hb ⟨fun m h => (by rw [h, node_view] at hb; cases hb),
    fun args h => (by rw [h, node_view] at hb; cases hb)⟩

/-- **Applying a symbol other than `rep` keeps `RepOk`**, if it is `check_rep` only where it reduces:
    an equation gives a subterm of an argument. -/
theorem repOk_app_gen {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hfr : f ≠ "rep") (hfu : f ≠ "union") (hfc : f = "check_rep" → sig.reduces f args = true)
    (h : ∀ a ∈ args, AllSub (RepOk es n) a) : AllSub (RepOk es n) (Tamarin.app sig f args) := by
  rcases app_cases f args with ⟨hred, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]
    refine allSub_node hfu ⟨fun m hm => absurd (node_inj hm).1 hfr, fun args' he' => ?_⟩ h
    obtain ⟨rfl, -⟩ := node_inj he'
    rw [hfc rfl] at hred; cases hred
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]; exact (h (node "aenc" [m, node "pk" [k]]) (by simp)).arg (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2k hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "cde" [m]) (by simp)).arg (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "scode" [m]) (by simp)).arg (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "shared" [m]) (by simp)).arg (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "sko" [m]) (by simp)).arg (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2 hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]; exact (h (node "senc" [m, k]) (by simp)).arg (by simp)

/-- The attacker's applications keep `RepOk`. -/
theorem repOk_app {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hc : sig.canApply f args = true) (h : ∀ a ∈ args, AllSub (RepOk es n) a) :
    AllSub (RepOk es n) (Tamarin.app sig f args) := by
  have hpub := Semantics.Signature.isPublic_of_canApply hc
  refine repOk_app_gen (by rintro rfl; rw [rep_priv] at hpub; cases hpub)
    (by rintro rfl; rw [union_priv] at hpub; cases hpub) (fun hfc => ?_) h
  subst hfc
  simp only [Semantics.Signature.canApply, check_rep_destr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  exact hc.2

/-- A protocol's application of a symbol other than `rep`, `check_rep` and `union`. -/
theorem repOk_app' {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "rep" ∧ f ≠ "union" ∧ f ≠ "check_rep") (h : ∀ a ∈ args, AllSub (RepOk es n) a) :
    AllSub (RepOk es n) (Tamarin.app sig f args) :=
  repOk_app_gen hf.1 hf.2.1 (fun hc => absurd hc hf.2.2) h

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

/-! ## Where the outputs' values come from -/

/-- A value that is no application (a fresh value). -/
def Atm (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop := x.view? AppF = none

/-- A value received before position `w`. -/
def Rcv (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop := ∃ u, u < w ∧ es[u]? = some (.st (.In x))

/-- A value taken apart from a value received before position `w`. -/
def Der (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop :=
  ∃ u m, u < w ∧ es[u]? = some (.st (.In m)) ∧ ∀ Q : Bytes → Prop, AllSub Q m → AllSub Q x

/-- A value received on a private channel: a stored `Message(c, x)` before position `w`. -/
def Msg (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop :=
  ∃ u c, u < w ∧ es[u]? = some (.st (.user (Fact.Message c x)))

theorem fresh_view (t n i : Nat) (hi : i < n) : (freshVec t n)[i].view? AppF = none := by
  rw [freshVec_get _ _ i hi]; exact bytes_disjoint.app_rnd _ _

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

theorem pw_base {u : Nat} {a0 a1 a2 a3 : Bytes} (h : es[u]? = some (.st (.user (Fact.State_1111 a0 a1 a2 a3)))) :
    Atm es u a2 := by
  obtain ⟨p, σ, hs, hst, -, -, -, rfl, -⟩ := origin_State_1111 hes h
  exact fresh_view _ _ 0 (by decide)

theorem sk_base {u : Nat} {a0 : Bytes} (h : es[u]? = some (.st (.user (Fact.State_1 a0)))) : Atm es u a0 := by
  obtain ⟨p, σ, hs, hst, -, rfl⟩ := origin_State_1 hes h
  exact fresh_view _ _ 0 (by decide)

/-- The server after `let <cypher, signed> = dshared(share)`: both are taken apart from the
    received `share` (`dshared` reduces: a stuck `dshared(share)` is no pair). -/
theorem let_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) :
    ∃ u' m, u' < u ∧ es[u']? = some (.st (.In m)) ∧ ∀ Q : Bytes → Prop, AllSub Q m → AllSub Q a1 ∧ AllSub Q a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', hst', hu', e0, e1, e2, e3, e4, e5⟩ := origin_Let_11111111111111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst' rfl
  obtain ⟨p'', σ'', hs'', hst'', hu'', -, -, -, e3', -⟩ := origin_State_1111111111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst'' rfl
  refine ⟨u3, σ''.«share.1», by omega, h3, fun Q hq => ?_⟩
  rw [e3'] at hq
  simp only [Tamarin.tuple, app_pair] at e0
  rcases app_cases "dshared" [σ'.«share.1»] with ⟨-, he⟩ | ⟨q, hq', hrw⟩
  · rw [he] at e0; exact absurd (node_inj e0).1 (by decide)
  · rcases mem_sig_rules hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw (by decide)).elim)
    obtain ⟨m, hm, hb⟩ := rewrite_transp hrw
    simp only [List.cons.injEq, and_true] at hm
    rw [hb] at e0
    rw [hm] at hq
    have hm' := hq.arg (a := m) (by simp)
    rw [e0] at hm'
    exact ⟨hm'.arg (by simp), hm'.arg (by simp)⟩

theorem sg_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : Der es u a5 := by
  obtain ⟨u', m, hu', hm, hq⟩ := let_ctx hes h
  exact ⟨u', m, hu', hm, fun Q h => (hq Q h).2⟩

/-- `let shared_k = adec(cypher, skV)`, last step: the `Let_` fact it consumed. -/
theorem ks_l2 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.user (Fact.Let_1111111111111101 a5 a0 a1 a2 a3 a4 a6 a7))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, h1⟩

/-- The pattern `<aenc(x, pk(y)), y>`. -/
theorem ks_l1 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111101 x a1 a2 a3 a4 a5 a6 a7)))) :
    ∃ u' y, u' < u ∧ es[u']? = some (.st (.user
      (Fact.Let_111111111111111 (node "pair" [node "aenc" [x, node "pk" [y]], y]) a1 a2 a3 a4 a5 a6 a7))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, _, by omega, by simpa only [Tamarin.tuple, app_pair, app_aenc, app_pk] using h1⟩

/-- `<cypher, skV>`, before the pattern. -/
theorem ks_l0 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111 x a1 a2 a3 a4 a5 a6 a7)))) :
    x = node "pair" [a2, a7] ∧
    ∃ u', u' < u ∧ es[u']? = some (.st (.user (Fact.State_11111111111111 a1 a2 a3 a4 a5 a6 a7))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨by simp only [Tamarin.tuple, app_pair], u1, by omega, h1⟩

/-- The server's `shared_k`: `cypher = aenc(shared_k, pk(y))`, taken apart from the received `share`. -/
theorem ks_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : Der es u a5 := by
  obtain ⟨u1, hu1, h1⟩ := ks_l2 hes h
  obtain ⟨u2, y, hu2, h2⟩ := ks_l1 hes h1
  obtain ⟨hx, u3, hu3, h3⟩ := ks_l0 hes h2
  obtain ⟨u4, m, hu4, h4, hq⟩ := let_ctx hes h3
  refine ⟨u4, m, by omega, h4, fun Q hm => ?_⟩
  have hc := (hq Q hm).1
  obtain ⟨-, hx⟩ := node_inj hx
  simp only [List.cons.injEq, and_true] at hx
  rw [← hx.1] at hc
  exact hc.arg (by simp)

theorem ch1_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) :
    Atm es u a0 := by
  obtain ⟨p, σ, hs, hst, -, rfl, -⟩ := origin_State_111111111111111111111111111 hes h
  exact fresh_view _ _ 0 (by decide)

/-- The server's fresh `kOTP`, in the state that `new kOTP` stored. -/
theorem ko1_atom {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) :
    a4.view? AppF = none := by
  obtain ⟨p, σ, hs, hst, -, -, -, -, -, rfl, -⟩ := origin_State_111111111111111111111111 hes h
  exact fresh_view _ _ 0 (by decide)

/-- The server's fresh `code`, in the state that `new code` stored. -/
theorem c1_atom {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) :
    a0.view? AppF = none := by
  obtain ⟨p, σ, hs, hst, -, rfl, -⟩ := origin_State_111111111111111111 hes h
  exact fresh_view _ _ 0 (by decide)

theorem co_base {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121111 a0 a1 a2 a3 a4)))) : Msg es u a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', hst', hu', e0, -⟩ := origin_Let_111111111121111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem1_linear hst' rfl
  exact ⟨u2, _, by omega, by rw [← e0]; exact h2⟩

theorem fr_base {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111111 a0 a1 a2 a3 a4 a5)))) : Atm es u a1 := by
  obtain ⟨p, σ, hs, hst, -, -, rfl, -⟩ := origin_State_1111111111211111111 hes h
  exact fresh_view _ _ 0 (by decide)

theorem ke_base {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : Atm es u a4 := by
  obtain ⟨p, σ, hs, hst, -, -, -, -, -, rfl⟩ := origin_State_1111111111212111 hes h
  exact fresh_view _ _ 0 (by decide)

theorem cd_base {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111 a0 a1 a2 a3 a4 a5)))) : Rcv es u a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem1_linear hst rfl
  exact ⟨u1, by omega, h1⟩

/-- `let kOTP = sdec(dsko(skosenc), shared_k)`, last step. -/
theorem ko_l2 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.user (Fact.Let_111111111121211111111101 a6 a0 a1 a2 a3 a4 a5 a7))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, h1⟩

/-- The pattern `<senc(x, y), y>`. -/
theorem ko_l1 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111101 x a1 a2 a3 a4 a5 a6 a7)))) :
    ∃ u' y, u' < u ∧ es[u']? = some (.st (.user
      (Fact.Let_11111111112121111111111 (node "pair" [node "senc" [x, y], y]) a1 a2 a3 a4 a5 a6 a7))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, _, by omega, by simpa only [Tamarin.tuple, app_pair, app_senc] using h1⟩

/-- `<dsko(skosenc), shared_k>`, before the pattern; `skosenc` was received. -/
theorem ko_l0 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11111111112121111111111 x a1 a2 a3 a4 a5 a6 a7)))) :
    x = node "pair" [Tamarin.app sig "dsko" [a6], a7] ∧ ∃ u', u' < u ∧ es[u']? = some (.st (.In a6)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', hst', hu', -, -, -, -, -, e5, -⟩ := origin_State_1111111111212111111111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem1_linear hst' rfl
  exact ⟨by simp only [Tamarin.tuple, app_pair], u2, by omega, by rw [← e5]; exact h2⟩

/-- The enclave's `kOTP`: `dsko(skosenc) = senc(kOTP, y)`, taken apart from the received `skosenc`. -/
theorem ko2_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : Der es u a6 := by
  obtain ⟨u1, hu1, h1⟩ := ko_l2 hes h
  obtain ⟨u2, y, hu2, h2⟩ := ko_l1 hes h1
  obtain ⟨hx, u3, hu3, h3⟩ := ko_l0 hes h2
  refine ⟨u3, a5, by omega, h3, fun Q hm => ?_⟩
  obtain ⟨-, hx⟩ := node_inj hx
  simp only [List.cons.injEq, and_true] at hx
  have hd := hx.1
  rcases app_cases "dsko" [a5] with ⟨-, he⟩ | ⟨q, hq', hrw⟩
  · rw [he] at hd; exact absurd (node_inj hd).1 (by decide)
  · rcases mem_sig_rules hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw (by decide)).elim)
    obtain ⟨m, hm', hb⟩ := rewrite_transp hrw
    simp only [List.cons.injEq, and_true] at hm'
    rw [hb] at hd
    rw [hm'] at hm
    have h1 := hm.arg (a := m) (by simp)
    rw [← hd] at h1
    exact h1.arg (by simp)

/-- `let challenge = sdec(cypher, shared_k)`, last step. -/
theorem ch_l2 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.user
      (Fact.Let_1111111111212111111111111101 a6 a0 a1 a2 a3 a4 a5 a7 a8 a9 a10))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, h1⟩

/-- The pattern `<senc(x, y), y>`. -/
theorem ch_l1 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111101 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) :
    ∃ u' y, u' < u ∧ es[u']? = some (.st (.user
      (Fact.Let_111111111121211111111111111 (node "pair" [node "senc" [x, y], y]) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_Let_1111111111212111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, _, by omega, by simpa only [Tamarin.tuple, app_pair, app_senc] using h1⟩

/-- `<cypher, shared_k>`, before the pattern; `cypher` was received. -/
theorem ch_l0 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111111111 x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) :
    x = node "pair" [a7, a10] ∧ ∃ u', u' < u ∧ es[u']? = some (.st (.In a7)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_Let_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', hst', hu', -, -, -, -, -, -, e6, -⟩ := origin_State_11111111112121111111111111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem1_linear hst' rfl
  exact ⟨by simp only [Tamarin.tuple, app_pair], u2, by omega, by rw [← e6]; exact h2⟩

/-- The enclave's `challenge`: `cypher = senc(challenge, y)`, received. -/
theorem ch2_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) :
    Der es u a6 := by
  obtain ⟨u1, hu1, h1⟩ := ch_l2 hes h
  obtain ⟨u2, y, hu2, h2⟩ := ch_l1 hes h1
  obtain ⟨hx, u3, hu3, h3⟩ := ch_l0 hes h2
  refine ⟨u3, a7, by omega, h3, fun Q hm => ?_⟩
  obtain ⟨-, hx⟩ := node_inj hx
  simp only [List.cons.injEq, and_true] at hx
  rw [← hx.1] at hm
  exact hm.arg (by simp)

theorem pw_State_11111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, pw_base hes h1⟩

theorem pw_State_111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Semistate_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Semistate_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Semistate_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Semistate_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Semistate_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111112121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111212 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Semistate_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121211 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111212111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112121111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111212111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121211111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_11111111112121111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111212111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_111111111121211111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111101 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_11111111112121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112121111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_111111111121211111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Semistate_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Semistate_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112121111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_1111111111212111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_1111111111212111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111212111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111211 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Let_111111111121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Let_111111111121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_Semistate_111111111121111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_11111111112111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_111111111121111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pw_Semistate_111111111121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_1111111111211111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_111111111121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pw_State_11111111112111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pw_State_1111111111211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11 a0 a1)))) : ∃ w, w ≤ u ∧ Atm es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_11 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, sk_base hes h1⟩

theorem sk_State_111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ Atm es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_11 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_1111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_1111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_11111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_1111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_1111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_Semistate_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := sk_Semistate_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11111111112 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_Semistate_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_11111111112 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := sk_Semistate_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_1111111111212 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_Semistate_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111112121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_1111111111212 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := sk_Semistate_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_111111111121211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_1111111111212111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_111111111121211 hes h1
  exact ⟨w, by omega, hr⟩

theorem sk_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sk_State_1111111111212111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ks_base hes h1⟩

theorem ks_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_1111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_11111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_Semistate_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_Semistate_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_11111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ Der es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_Let_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_11111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_Let_1111111111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_Let_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_Let_1111111111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_1111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_11111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_1111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_11111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_1111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_Semistate_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_1111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := ks_Semistate_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ Der es w a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ks_State_1111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ Der es w a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ks_State_111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ch1_State_1111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ Atm es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ch1_base hes h1⟩

theorem co_State_1111111111211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Msg es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, co_base hes h1⟩

theorem fr_State_11111111112111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, fr_base hes h1⟩

theorem ke_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ke_base hes h1⟩

theorem ke_State_111111111121211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ Atm es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ke_State_11111111112121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ke_State_1111111111212111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ke_State_111111111121211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ke_State_11111111112121111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Atm es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ke_State_1111111111212111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem cd_State_11111111112121111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ Rcv es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, cd_base hes h1⟩

theorem ko2_Semistate_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ko2_base hes h1⟩

theorem ko2_State_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_Semistate_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_Let_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Der es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_State_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_State_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ Der es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_Let_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_State_11111111112121111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ Der es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_State_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_Let_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_State_11111111112121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_Let_1111111111212111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_Let_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_State_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_Let_1111111111212111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem ko2_State_1111111111212111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ko2_State_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ch2_State_1111111111212111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ch2_base hes h1⟩

theorem sg_Let_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, sg_base hes h1⟩

theorem sg_Let_1111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111101 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sg_Let_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sg_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sg_Let_1111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem sg_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ Der es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sg_State_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩


end Chains

/-! ## The attacker's knowledge -/

/-- A node of a symbol other than `rep`, `check_rep` and `union`. -/
theorem allSub_node' {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "rep" ∧ f ≠ "check_rep" ∧ f ≠ "union") (h : ∀ a ∈ args, AllSub (RepOk es n) a) :
    AllSub (RepOk es n) (node f args) :=
  allSub_node hf.2.2 ⟨fun m hm => absurd (node_inj hm).1 hf.1, fun args' he => absurd (node_inj he).1 hf.2.1⟩ h

/-- Applications of symbols other than `rep`, `check_rep` and `union` to values with `RepOk`. -/
macro "repok_tac" : tactic => `(tactic| repeat (first
  | assumption
  | exact repOk_atom (bytes_disjoint.app_lit _)
  | (refine repOk_app' (by decide) (fun a ha => ?_)
     simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
     first | subst ha | (rcases ha with ha | ha <;> subst ha))))

/-- **The attacker's knowledge at every prefix `pre` of a trace with the restrictions has `RepOk`,
    with its `SessionP` events before the end of `pre`.** -/
theorem knows_repOk {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hr : Restrictions (build es)) :
    ∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) →
      AllSub (RepOk es pre.length) b := by
  refine knows_prefix_inductionP (fun pre hp ih b hk => ?_)
  have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) →
      AllSub (RepOk es pre.length) m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact (ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk').mono
      (fun s hs => hs.mono (by omega))
  have rcv : ∀ {w : Nat} {x : Bytes}, w < pre.length → Rcv es w x → AllSub (RepOk es pre.length) x :=
    fun hw ⟨u, hu, h⟩ => known_in (by omega) h
  have der : ∀ {w : Nat} {x : Bytes}, w < pre.length → Der es w x → AllSub (RepOk es pre.length) x :=
    fun hw ⟨u, m, hu, h, hq⟩ => hq _ (known_in (by omega) h)
  refine Bytes.AttackerKnows.induction (AllSub (RepOk es pre.length)) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact repOk_atom (bytes_disjoint.app_lit l)
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · exact repOk_app hc hargs
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨n, hn, hnet⟩ := net_of_base hp hx
    rcases net_origin hes hnet with ⟨pre', s, -, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, ho', hpos⟩
    · exact repOk_atom (bytes_disjoint.app_rnd _ _)
    · subst ho'
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, eventKeyskV_0_1111111, p_0_111111111, p_1_111111111, p_0_1111111111, server_0_11111111111, inshare_0_111111111111, letcyphersigneddsharedshare_0_1111111111111, letcyphersigneddsharedshare_1_1111111111111, letsharedkadeccypherskV_0_11111111111111, letsharedkadeccypherskV_1_11111111111111, letsharedkadeccypherskV_2_11111111111111, ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111, ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111, eventSessionVpkskVsharedk_0_1111111111111111, newcode_0_11111111111111111, outpcchannelcode_0_111111111111111111, outpcchannelcode_1_111111111111111111, insccypher_0_1111111111111111111, letcodebsdecdscodesccyphersharedk_0_11111111111111111111, letcodebsdecdscodesccyphersharedk_1_11111111111111111111, letcodebsdecdscodesccyphersharedk_2_11111111111111111111, ifcodebcode_0_111111111111111111111, ifcodebcode_1_111111111111111111111, eventProvScode_0_1111111111111111111111, newkOTP_0_11111111111111111111111, p_0_1111111111111111111111111, p_1_1111111111111111111111111, newchallenge_0_11111111111111111111111111, eventChallchallengesharedk_0_111111111111111111111111111, inhashed_0_11111111111111111111111111111, ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111, ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111, eventAcceptpwchallenge_0_1111111111111111111111111111111, p_0_11111111111111111111111111111111, p_0_1111111111111111111111111111112, p_0_1111111111111111111112, p_0_1111111111111112, p_0_11111111112, p_1_11111111112, p_0_111111111121, user_0_1111111111211, inpcchannelcode_0_11111111112111, inpcchannelcode_1_11111111112111, eventProvUcode_0_111111111121111, p_0_11111111112111111, p_1_11111111112111111, newfr_0_111111111121111111, eventAskUpwfr_0_1111111111211111111, outcuchannelpwfr_0_11111111112111111111, outcuchannelpwfr_1_11111111112111111111, p_0_111111111121111111111, p_0_1111111111212, p_1_1111111111212, enclave_0_11111111112121, newsharedk_0_111111111121211, eventSessionPpkskVsharedk_0_1111111111212111, incdcode_0_111111111121211111, eventProvEdcdecdcode_0_1111111111212111111, inskosenc_0_111111111121211111111, letkOTPsdecdskoskosencsharedk_0_1111111111212111111111, letkOTPsdecdskoskosencsharedk_1_1111111111212111111111, letkOTPsdecdskoskosencsharedk_2_1111111111212111111111, p_0_11111111112121111111111, p_1_11111111112121111111111, incuchannelpwfr_0_111111111121211111111111, incuchannelpwfr_1_111111111121211111111111, incypher_0_1111111111212111111111111, letchallengesdeccyphersharedk_0_11111111112121111111111111, letchallengesdeccyphersharedk_1_11111111112121111111111111, letchallengesdeccyphersharedk_2_11111111112121111111111111, eventAskpwchallengefrsharedk_0_111111111121211111111111111, p_0_11111111112121111111111111111] at ho; done)
      · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `loc ≠ 'loc'`
        simp only [ReportRule, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
        have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
        have hxl := known_in (by omega) hin
        simp only [Tamarin.tuple, app_pair] at hxl
        have hloc : σ.loc ≠ pub "loc" :=
          hr.1 _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 σ.loc) (by simp [ReportRule]))
        simp only [ReportRule, List.getElem_cons_zero, app_rep]
        refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
          (fun a ha => ?_)
        · obtain ⟨-, hargs⟩ := node_inj hm
          simp only [List.cons.injEq, and_true] at hargs
          exact absurd hargs.2 hloc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hxl.arg (by simp)
          · exact hxl.arg (by simp)
      · -- the password `pw`
        simp only [outpw_0_111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, -, hw⟩ := pw_State_111111 hes h1
        simp only [outpw_0_111111, List.getElem_cons_zero]
        exact repOk_atom hw
      · -- `pk(skV)`
        simp only [outpkskV_0_11111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, -, hw⟩ := sk_State_11111111 hes h1
        have := repOk_atom (es := es) (n := pre.length) hw
        simp only [outpkskV_0_11111111, List.getElem_cons_zero]
        repok_tac
      · -- the server's `sko(senc(kOTP, shared_k))`
        simp only [outskosenckOTPsharedk_0_111111111111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outskosenckOTPsharedk_0_111111111111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, hw1, hks⟩ := ks_State_111111111111111111111111 hes h1
        have := repOk_atom (es := es) (n := pre.length) (ko1_atom hes h1)
        have := der (by omega) hks
        simp only [outskosenckOTPsharedk_0_111111111111111111111111, List.getElem_cons_zero]
        repok_tac
      · -- the server's `senc(challenge, shared_k)`
        simp only [outsencchallengesharedk_0_1111111111111111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencchallengesharedk_0_1111111111111111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, hw1, hks⟩ := ks_State_1111111111111111111111111111 hes h1
        obtain ⟨w2, hw2, hch⟩ := ch1_State_1111111111111111111111111111 hes h1
        have := repOk_atom (es := es) (n := pre.length) hch
        have := der (by omega) hks
        simp only [outsencchallengesharedk_0_1111111111111111111111111111, List.getElem_cons_zero]
        repok_tac
      · -- the user's `cde(code)`, for the `code` received on the private channel `pc`
        simp only [outcdecode_0_1111111111211111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, -, u2, c, hu2, h2⟩ := co_State_1111111111211111 hes h1
        have hcode : AllSub (RepOk es pre.length) σ.«code.2» := by
          rcases origin_Message hes h2 with ⟨p', σ', hs', hst', -, -, e1⟩ | ⟨p', σ', hs', hst', -, -, e1⟩
          · obtain ⟨u3, -, h3, -⟩ := prem0_linear hst' rfl
            rw [← e1]
            exact repOk_atom (c1_atom hes h3)
          · obtain ⟨u3, -, h3, -⟩ := prem0_linear hst' rfl
            obtain ⟨w1, -, hw1⟩ := pw_State_11111111112111111111 hes h3
            obtain ⟨w2, -, hw2⟩ := fr_State_11111111112111111111 hes h3
            have := repOk_atom (es := es) (n := pre.length) hw1
            have := repOk_atom (es := es) (n := pre.length) hw2
            rw [← e1]
            simp only [Tamarin.tuple]
            repok_tac
        simp only [outcdecode_0_1111111111211111, List.getElem_cons_zero]
        repok_tac
      · -- the enclave's `shared(<aenc(k, pk(skV)), rep(aenc(k, pk(skV)), 'loc')>)` after `SessionP(pk(skV), k)`
        simp only [outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, List.length_cons,
          List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, -, hk⟩ := ke_State_11111111112121111 hes h1
        obtain ⟨w2, -, hs⟩ := sk_State_11111111112121111 hes h1
        obtain ⟨p1, σ1, hs1, hst1, hp1, e0, e1, e2, e3, e4⟩ := origin_State_11111111112121111 hes h1
        have hsp := act_of_step trace_disjoint hst1 (a := Action.SessionP (pk(σ1.«skV.1»)) σ1.«shared_k.2»)
          (by simp [eventSessionPpkskVsharedk_0_1111111111212111])
        rw [e3, e4, app_pk] at hsp
        have haenc : AllSub (RepOk es pre.length) (node "aenc" [σ.«shared_k.2», node "pk" [σ.«skV.1»]]) := by
          refine allSub_node' (by decide) (fun a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact repOk_atom hk
          · exact allSub_node' (by decide) (fun a ha => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact repOk_atom hs)
        simp only [outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, List.getElem_cons_zero,
          Tamarin.tuple, app_pair, app_shared, app_aenc, app_pk, app_rep]
        refine allSub_node' (by decide) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        refine allSub_node' (by decide) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact haenc
        · refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
            (fun a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true] at hargs
            exact ⟨σ.«shared_k.2», node "pk" [σ.«skV.1»], hargs.symm, _,
              by simp only [eventSessionPpkskVsharedk_0_1111111111212111] at hp1 hu1 ⊢; omega, hsp⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact haenc
            · exact repOk_atom (bytes_disjoint.app_lit _)
      · -- the enclave's `dscode(senc(dcde(cdcode), k))`
        simp only [outdscodesencdcdecdcodesharedk_0_11111111112121111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outdscodesencdcdecdcodesharedk_0_11111111112121111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, hw1, hk⟩ := ke_State_11111111112121111111 hes h1
        obtain ⟨w2, hw2, hc⟩ := cd_State_11111111112121111111 hes h1
        have := repOk_atom (es := es) (n := pre.length) hk
        have := rcv (by omega) hc
        simp only [outdscodesencdcdecdcodesharedk_0_11111111112121111111, List.getElem_cons_zero]
        repok_tac
      · -- the enclave's `<h(pw), hash(kOTP, challenge)>`
        simp only [outhpwhashkOTPchallenge_0_1111111111212111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outhpwhashkOTPchallenge_0_1111111111212111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, hw1, hpw⟩ := pw_State_1111111111212111111111111111 hes h1
        obtain ⟨w2, hw2, hko⟩ := ko2_State_1111111111212111111111111111 hes h1
        obtain ⟨w3, hw3, hch⟩ := ch2_State_1111111111212111111111111111 hes h1
        have := repOk_atom (es := es) (n := pre.length) hpw
        have := der (by omega) hko
        have := der (by omega) hch
        simp only [outhpwhashkOTPchallenge_0_1111111111212111111111111111, List.getElem_cons_zero, Tamarin.tuple]
        repok_tac

/-! ## The lemma -/

/-- **`key_ex`**: `SessionV(pk(skV), shared_k)` follows the check
    `aenc(shared_k, pk(skV)) = check_rep(signed, 'loc')`, where `signed` is taken apart from the received
    `share`; the attacker knew `share`, so the check is not stuck: `signed = rep(aenc(k, pk(skV)), 'loc')`
    with `SessionP(pk(skV), k)` before, and `k = shared_k`. -/
theorem key_ex_proof : key_ex := by
  intro tr hreach hlin hr pka k t1 hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, outpw_0_111111, eventKeyskV_0_1111111, outpkskV_0_11111111, p_0_111111111, p_1_111111111, p_0_1111111111, server_0_11111111111, inshare_0_111111111111, letcyphersigneddsharedshare_0_1111111111111, letcyphersigneddsharedshare_1_1111111111111, letsharedkadeccypherskV_0_11111111111111, letsharedkadeccypherskV_1_11111111111111, letsharedkadeccypherskV_2_11111111111111, ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111, ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111, newcode_0_11111111111111111, outpcchannelcode_0_111111111111111111, outpcchannelcode_1_111111111111111111, insccypher_0_1111111111111111111, letcodebsdecdscodesccyphersharedk_0_11111111111111111111, letcodebsdecdscodesccyphersharedk_1_11111111111111111111, letcodebsdecdscodesccyphersharedk_2_11111111111111111111, ifcodebcode_0_111111111111111111111, ifcodebcode_1_111111111111111111111, eventProvScode_0_1111111111111111111111, newkOTP_0_11111111111111111111111, outskosenckOTPsharedk_0_111111111111111111111111, p_0_1111111111111111111111111, p_1_1111111111111111111111111, newchallenge_0_11111111111111111111111111, eventChallchallengesharedk_0_111111111111111111111111111, outsencchallengesharedk_0_1111111111111111111111111111, inhashed_0_11111111111111111111111111111, ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111, ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111, eventAcceptpwchallenge_0_1111111111111111111111111111111, p_0_11111111111111111111111111111111, p_0_1111111111111111111111111111112, p_0_1111111111111111111112, p_0_1111111111111112, p_0_11111111112, p_1_11111111112, p_0_111111111121, user_0_1111111111211, inpcchannelcode_0_11111111112111, inpcchannelcode_1_11111111112111, eventProvUcode_0_111111111121111, outcdecode_0_1111111111211111, p_0_11111111112111111, p_1_11111111112111111, newfr_0_111111111121111111, eventAskUpwfr_0_1111111111211111111, outcuchannelpwfr_0_11111111112111111111, outcuchannelpwfr_1_11111111112111111111, p_0_111111111121111111111, p_0_1111111111212, p_1_1111111111212, enclave_0_11111111112121, newsharedk_0_111111111121211, eventSessionPpkskVsharedk_0_1111111111212111, outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, incdcode_0_111111111121211111, eventProvEdcdecdcode_0_1111111111212111111, outdscodesencdcdecdcodesharedk_0_11111111112121111111, inskosenc_0_111111111121211111111, letkOTPsdecdskoskosencsharedk_0_1111111111212111111111, letkOTPsdecdskoskosencsharedk_1_1111111111212111111111, letkOTPsdecdskoskosencsharedk_2_1111111111212111111111, p_0_11111111112121111111111, p_1_11111111112121111111111, incuchannelpwfr_0_111111111121211111111111, incuchannelpwfr_1_111111111121211111111111, incypher_0_1111111111212111111111111, letchallengesdeccyphersharedk_0_11111111112121111111111111, letchallengesdeccyphersharedk_1_11111111112121111111111111, letchallengesdeccyphersharedk_2_11111111112121111111111111, eventAskpwchallengefrsharedk_0_111111111121211111111111111, outhpwhashkOTPchallenge_0_1111111111212111111111111111, p_0_11111111112121111111111111111] at hm; done)
  simp only [eventSessionVpkskVsharedk_0_1111111111111111, List.mem_singleton, Action.SessionV.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, hst1, hp1, e0, e1, e2, e3, e4, e5, e6, e7⟩ := origin_State_1111111111111111 hes h1
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst1
    (a := Action.Pred_Eq aenc(σ1.«shared_k.1», pk(σ1.«skV.1»)) (check_rep(σ1.«signed.1», pub "loc")))
    (by simp [ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111]))
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨w, hw, u3, m, hu3, h3, hq⟩ := sg_State_111111111111111 hes h2
  obtain ⟨pre', hpfx, hpos', hk, -⟩ := in_origin hes h3
  have hok := knows_repOk hes hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  have hsg := hq _ hok
  simp only [app_aenc, app_pk] at heq
  rcases app_check_rep σ1.«signed.1» (pub "loc") with hc | ⟨m', hrep, he⟩
  · rw [hc] at heq; exact absurd (node_inj heq).1 (by decide)
  · rw [he] at heq
    obtain ⟨k', p', hk', j, hj, hsp⟩ := hsg.self.1 m' hrep
    rw [← heq] at hk'
    obtain ⟨-, hk'⟩ := node_inj hk'
    simp only [List.cons.injEq, and_true] at hk'
    refine ⟨j, ?_, by simp only [eventSessionVpkskVsharedk_0_1111111111111111,
      ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111] at *; omega⟩
    rw [← e7, ← e5, app_pk, hk'.1, hk'.2]
    exact hsp

end KeyEx

/-! ## `valid` -/

namespace Valid

open KeyEx Tamarin.SapicLoc

/-- No roles are needed here; `rewrite_transp2k` and `rewrite_transp2` are stated in a section with
    an `AppRoles` instance. -/
local instance : AppRoles := { role := fun _ => none }

/-! ### Secrets and where values come from -/

/-- The verifier key: the state `State_1(skV)` after `new skV` is stored at `w`. -/
def VKAt (es : List (Entry Fact Action)) (w : Nat) (sk : Bytes) : Prop :=
  es[w]? = some (.st (.user (Fact.State_1 sk)))

def VKey (es : List (Entry Fact Action)) (sk : Bytes) : Prop := ∃ w, VKAt es w sk

/-- An enclave's session key: its state `State_1111111111212111(…, k)` after `new shared_k`. -/
def EKAt (es : List (Entry Fact Action)) (w : Nat) (k : Bytes) : Prop :=
  ∃ a0 a1 a2 a3 : Bytes, es[w]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 k)))

def EKey (es : List (Entry Fact Action)) (k : Bytes) : Prop := ∃ w, EKAt es w k

/-- A server's challenge: its state after `new challenge`. -/
def ChAt (es : List (Entry Fact Action)) (w : Nat) (c : Bytes) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes,
    es[w]? = some (.st (.user (Fact.State_111111111111111111111111111 c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))

def Chal (es : List (Entry Fact Action)) (c : Bytes) : Prop := ∃ w, ChAt es w c

/-- The password: the state `State_1111(cu, pc, pw, skV)` after `new pw` is stored at `w`. -/
def PWAt (es : List (Entry Fact Action)) (w : Nat) (pw : Bytes) : Prop :=
  ∃ a0 a1 a3 : Bytes, es[w]? = some (.st (.user (Fact.State_1111 a0 a1 pw a3)))

def PW (es : List (Entry Fact Action)) (pw : Bytes) : Prop := ∃ w, PWAt es w pw

/-- The server passed its check on `signed` for its key `shared_k` and `skV`. -/
def VCAt (es : List (Entry Fact Action)) (w : Nat) (skV k signed : Bytes) : Prop :=
  ∃ a0 a1 a2 a3 a4 : Bytes, es[w]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 k signed skV)))

/-- The server received `shared(<cypher, signed>)` before position `w`. -/
def ShAt (es : List (Entry Fact Action)) (w : Nat) (c s : Bytes) : Prop :=
  ∃ u, u < w ∧ es[u]? = some (.st (.In (node "shared" [node "pair" [c, s]])))

/-- The user logged `AskU(pw, fr)`. -/
def AUAt (es : List (Entry Fact Action)) (w : Nat) (pw fr : Bytes) : Prop :=
  ∃ t3, ActionAt (build es) t3 (LAction.user (Action.AskU pw fr))

/-- `v` is the fresh value of a step of rule `r`. -/
def FreshOf (es : List (Entry Fact Action)) (r : Rule Fact Action) (v : Bytes) : Prop :=
  ∃ q σ hs, StepAt rules es q r σ hs ∧ v = freshValue (q.length + 0) 32

/-- The user's `fr`. -/
def FrF (es : List (Entry Fact Action)) (w : Nat) (x : Bytes) : Prop := FreshOf es newfr_0_111111111121111111 x

/-- No secret: no verifier key, no enclave session key, no server challenge. -/
def NotSec (es : List (Entry Fact Action)) (b : Bytes) : Prop := ¬ VKey es b ∧ ¬ EKey es b ∧ ¬ Chal es b

section Base

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

theorem pv_base {u : Nat} {a0 a1 a2 a3 : Bytes} (h : es[u]? = some (.st (.user (Fact.State_1111 a0 a1 a2 a3)))) :
    PWAt es u a2 := ⟨a0, a1, a3, h⟩
theorem vkv_base {u : Nat} {a0 : Bytes} (h : es[u]? = some (.st (.user (Fact.State_1 a0)))) : VKAt es u a0 := h
theorem ekv_base {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : EKAt es u a4 := ⟨a0, a1, a2, a3, h⟩
theorem chv_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) :
    ChAt es u a0 := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, h⟩
theorem vv_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : VCAt es u a7 a5 a6 :=
  ⟨a0, a1, a2, a3, a4, h⟩
theorem frv_base {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111111 a0 a1 a2 a3 a4 a5)))) : FrF es u a1 := by
  obtain ⟨p, σ, hs, hst, -, -, e, -, -, -, -⟩ := origin_State_1111111111211111111 hes h
  exact ⟨p, σ, hs, hst, by rw [← e]; dsimp only [newfr_0_111111111121111111.«fr.1»]; exact freshVec_get _ _ 0 (by decide)⟩

/-- The server after `let <cypher, signed> = dshared(share)`: it received `shared(<cypher, signed>)`. -/
theorem sh_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ShAt es u a1 a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', hst', hu', e0, e1, e2, e3, e4, e5⟩ := origin_Let_11111111111111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst' rfl
  obtain ⟨p'', σ'', hs'', hst'', hu'', -, -, -, e3', -⟩ := origin_State_1111111111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst'' rfl
  refine ⟨u3, by omega, ?_⟩
  rw [e3'] at h3
  simp only [Tamarin.tuple, app_pair] at e0
  rcases app_cases "dshared" [σ'.«share.1»] with ⟨-, he⟩ | ⟨q, hq', hrw⟩
  · rw [he] at e0; exact absurd (node_inj e0).1 (by decide)
  · rcases mem_sig_rules hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw (by decide)).elim)
    obtain ⟨m, hm, hb⟩ := rewrite_transp hrw
    simp only [List.cons.injEq, and_true] at hm
    rw [hb] at e0
    rw [hm, e0] at h3
    exact h3

/-- The enclave received `<pw, fr>` on the private channel `cu`: the user logged `AskU(pw, fr)` (the
    server's `Message(pc, code)` carries its fresh `code`, no pair). -/
theorem enc_askU2 {u : Nat} {x a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111 x a1 a2 a3 a4 a5 a6 a7 a8)))) (pw fr : Bytes)
    (hx : x = ⟪pw, fr⟫) : ∃ t3, ActionAt (build es) t3 (LAction.user (Action.AskU pw fr)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111 hes h
  obtain ⟨u1, -, h1, -⟩ := prem1_linear hst rfl
  rcases origin_Message hes h1 with ⟨p', σ', hs', hst', -, -, e1⟩ | ⟨p', σ', hs', hst', -, -, e1⟩
  · exfalso
    obtain ⟨u2, -, h2, -⟩ := prem0_linear hst' rfl
    have hc := c1_atom hes h2
    rw [e1, hx] at hc
    simp only [Tamarin.tuple, app_pair, node_view] at hc
    cases hc
  · obtain ⟨hp, hf⟩ := pair_inj app_pair (e1.trans hx)
    obtain ⟨u2, -, h2, -⟩ := prem0_linear hst' rfl
    obtain ⟨p'', σ'', hs'', hst'', -, -, f1, -, f3, -, -⟩ := origin_State_11111111112111111111 hes h2
    have := act_of_step trace_disjoint hst'' (a := Action.AskU σ''.«pw.1» σ''.«fr.1»)
      (by simp [eventAskUpwfr_0_1111111111211111111])
    rw [f3, f1, hp, hf] at this
    exact ⟨_, this⟩

theorem au_base {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) :
    AUAt es u a3 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111 hes h
  obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
  exact enc_askU2 hes h1 _ _ rfl

theorem fresh_of_vkey {sk : Bytes} (h : VKey es sk) : FreshOf es newskV_0_ sk := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, e⟩ := origin_State_1 hes hw
  exact ⟨q, σ, hs, hst, by rw [← e]; dsimp only [newskV_0_.«skV.1»]; exact freshVec_get _ _ 0 (by decide)⟩

theorem fresh_of_ekey {k : Bytes} (h : EKey es k) : FreshOf es newsharedk_0_111111111121211 k := by
  obtain ⟨w, a0, a1, a2, a3, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, -, -, -, e⟩ := origin_State_1111111111212111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newsharedk_0_111111111121211.«shared_k.2»]; exact freshVec_get _ _ 0 (by decide)

theorem fresh_of_chal {c : Bytes} (h : Chal es c) : FreshOf es newchallenge_0_11111111111111111111111111 c := by
  obtain ⟨w, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, e, -⟩ := origin_State_111111111111111111111111111 hes hw
  refine ⟨q, σ, hs, hst, ?_⟩
  rw [← e]; dsimp only [newchallenge_0_11111111111111111111111111.«challenge.1»]
  exact freshVec_get _ _ 0 (by decide)

theorem fresh_of_pw {pw : Bytes} {w : Nat} (h : PWAt es w pw) : FreshOf es newpw_0_111 pw := by
  obtain ⟨a0, a1, a3, hw⟩ := h
  obtain ⟨q, σ, hs, hst, -, -, -, e, -⟩ := origin_State_1111 hes hw
  exact ⟨q, σ, hs, hst, by rw [← e]; dsimp only [newpw_0_111.«pw.1»]; exact freshVec_get _ _ 0 (by decide)⟩

theorem notSec_of {b : Bytes}
    (h : ∀ r, FreshOf es r b → r = newskV_0_ ∨ r = newsharedk_0_111111111121211 ∨
      r = newchallenge_0_11111111111111111111111111 → False) : NotSec es b :=
  ⟨fun hv => h _ (fresh_of_vkey hes hv) (.inl rfl), fun hk => h _ (fresh_of_ekey hes hk) (.inr (.inl rfl)),
   fun hc => h _ (fresh_of_chal hes hc) (.inr (.inr rfl))⟩

theorem notSec_node {f : String} {args : List Bytes} : NotSec es (node f args) :=
  notSec_of hes (fun r ⟨q, σ, hs, _, he⟩ _ => node_ne_fresh bytes_disjoint _ _ _ _ he)

theorem notSec_lit (l : ByteArray) : NotSec es (Literal.literalToBytes l) :=
  notSec_of hes (fun r ⟨q, σ, hs, _, he⟩ _ => lit_ne_fresh bytes_disjoint _ _ _ he)

theorem notSec_rand {pre' : List (Entry Fact Action)} {s : Nat}
    (hp : pre' ++ [.rnd s, .net (freshValue pre'.length s)] <+: es) : NotSec es (freshValue pre'.length s) := by
  refine notSec_of hes (fun r ⟨q, σ, hs, hst, he⟩ hr => ?_)
  have h0 : 0 < r.nFresh := by rcases hr with rfl | rfl | rfl <;> decide
  exact hst.fresh_ne_rand h0 hp he.symm

/-- A fresh value of another rule than `new skV`, `new shared_k` and `new challenge`. -/
theorem notSec_fresh {r : Rule Fact Action} {b : Bytes} (hf : FreshOf es r b) (hr : 0 < r.nFresh)
    (h1 : r.name ≠ newskV_0_.name) (h2 : r.name ≠ newsharedk_0_111111111121211.name)
    (h3 : r.name ≠ newchallenge_0_11111111111111111111111111.name) : NotSec es b := by
  obtain ⟨q, σ, hs, hst, he⟩ := hf
  refine notSec_of hes (fun r' ⟨q', σ', hs', hst', he'⟩ hr' => ?_)
  rcases hr' with rfl | rfl | rfl
  · exact hst.fresh_ne rule_names_nodup hst' hr (by decide) h1 (he.symm.trans he')
  · exact hst.fresh_ne rule_names_nodup hst' hr (by decide) h2 (he.symm.trans he')
  · exact hst.fresh_ne rule_names_nodup hst' hr (by decide) h3 (he.symm.trans he')

theorem fresh_atom' {r : Rule Fact Action} {b : Bytes} (hf : FreshOf es r b) : b.view? AppF = none := by
  obtain ⟨q, σ, hs, hst, rfl⟩ := hf
  exact bytes_disjoint.app_rnd _ _

theorem pv_State_11111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, pv_base hes h1⟩

theorem pv_State_111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111211 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_111111111121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_111111111121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_111111111121111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_111111111121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111211111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111211111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111112121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111212 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121211 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111212111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112121111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111212111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121211111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112121111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121211111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_11111111112121111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111212111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_111111111121211111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111101 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_11111111112121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112121111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_111111111121211111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112121111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121211111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121211111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111112121111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111212111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111112121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_1111111111212111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_1111111111212111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111212111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ PWAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_11111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_11111111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111 a0 a1 a2 a3 a4 a5 a6)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_11111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_1111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111101 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_1111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ PWAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ PWAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Let_1111111111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Let_1111111111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ PWAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ PWAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ PWAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_Semistate_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ PWAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ PWAt es w a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := pv_Semistate_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ PWAt es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ PWAt es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_11111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ PWAt es w a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_1111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_111111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) : ∃ w, w ≤ u ∧ PWAt es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_11111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem pv_State_1111111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) : ∃ w, w ≤ u ∧ PWAt es w a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := pv_State_111111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11 {u : Nat} {a0 a1 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11 a0 a1)))) : ∃ w, w ≤ u ∧ VKAt es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl⟩ := origin_State_11 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vkv_base hes h1⟩

theorem vkv_State_111 {u : Nat} {a0 a1 a2 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111 a0 a1 a2)))) : ∃ w, w ≤ u ∧ VKAt es w a2 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl⟩ := origin_State_111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_11 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_1111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_1111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_11111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_1111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_1111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_11111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_Semistate_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_1111111111 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_Semistate_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11111111112 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_1111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_Semistate_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_111111111121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_11111111112 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_111111111121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_Semistate_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_1111111111212 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_111111111121 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_Semistate_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111112121 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_1111111111212 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11111111112121 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_Semistate_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_111111111121211 {u : Nat} {a0 a1 a2 a3 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211 a0 a1 a2 a3)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_11111111112121 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_1111111111212111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_111111111121211 hes h1
  exact ⟨w, by omega, hr⟩

theorem vkv_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ VKAt es w a3 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vkv_State_1111111111212111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ekv_State_11111111112121111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ EKAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, ekv_base hes h1⟩

theorem ekv_State_111111111121211111 {u : Nat} {a0 a1 a2 a3 a4 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111 a0 a1 a2 a3 a4)))) : ∃ w, w ≤ u ∧ EKAt es w a4 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ekv_State_11111111112121111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ekv_State_1111111111212111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ EKAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111212111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ekv_State_111111111121211111 hes h1
  exact ⟨w, by omega, hr⟩

theorem ekv_State_11111111112121111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ EKAt es w a5 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := ekv_State_1111111111212111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem chv_State_1111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ ChAt es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, chv_base hes h1⟩

theorem chv_State_11111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ ChAt es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := chv_State_1111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem chv_State_111111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) : ∃ w, w ≤ u ∧ ChAt es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := chv_State_11111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem chv_State_1111111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) : ∃ w, w ≤ u ∧ ChAt es w a0 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := chv_State_111111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sh_Let_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ ShAt es w a2 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, sh_base hes h1⟩

theorem sh_Let_1111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111101 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ ShAt es w a2 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sh_Let_111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem sh_State_111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ ShAt es w a1 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := sh_Let_1111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_11111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111 a0 a1 a2 a3 a4 a5 a6 a7)))) : ∃ w, w ≤ u ∧ VCAt es w a7 a5 a6 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, vv_base hes h1⟩

theorem vv_State_111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ VCAt es w a8 a6 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_11111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_Semistate_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ VCAt es w a8 a6 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_1111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8)))) : ∃ w, w ≤ u ∧ VCAt es w a8 a6 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_Semistate_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_11111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ VCAt es w a9 a7 a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_1111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_Let_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ VCAt es w a10 a8 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_11111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_Let_1111111111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ VCAt es w a10 a8 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_Let_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ VCAt es w a10 a8 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_Let_1111111111111111111101 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_1111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ VCAt es w a10 a8 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_11111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ VCAt es w a10 a8 a9 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_1111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ VCAt es w a11 a9 a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_11111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_1111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ VCAt es w a11 a9 a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_Semistate_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Semistate_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ VCAt es w a11 a9 a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Semistate_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_1111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_11111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))) : ∃ w, w ≤ u ∧ VCAt es w a11 a9 a10 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1⟩ := prem0_stored hst rfl
  obtain ⟨w, hw, hr⟩ := vv_Semistate_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ VCAt es w a12 a10 a11 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_11111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem vv_State_1111111111111111111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))) : ∃ w, w ≤ u ∧ VCAt es w a12 a10 a11 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := vv_State_111111111111111111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem frv_State_11111111112111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112111111111 a0 a1 a2 a3 a4 a5)))) : ∃ w, w ≤ u ∧ FrF es w a1 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, frv_base hes h1⟩

theorem au_State_11111111112121111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_11111111112121111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))) : ∃ w, w ≤ u ∧ AUAt es w a3 a7 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_11111111112121111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  exact ⟨u1, by omega, au_base hes h1⟩

theorem au_Let_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ AUAt es w a4 a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := au_State_11111111112121111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem au_Let_1111111111212111111111111101 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.Let_1111111111212111111111111101 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ AUAt es w a4 a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_Let_1111111111212111111111111101 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := au_Let_111111111121211111111111111 hes h1
  exact ⟨w, by omega, hr⟩

theorem au_State_111111111121211111111111111 {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111121211111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) : ∃ w, w ≤ u ∧ AUAt es w a3 a8 := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_111111111121211111111111111 hes h
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, hw, hr⟩ := au_Let_1111111111212111111111111101 hes h1
  exact ⟨w, by omega, hr⟩


/-- The password is unique: its rule `new pw` happens once (`single_session`). -/
theorem pw_unique (hl : LinearE es) (hss : single_session (build es)) {w w' : Nat} {p p' : Bytes}
    (h : PWAt es w p) (h' : PWAt es w' p') : p = p' := by
  have o0 : Once rules es Init :=
    once_of_act trace_disjoint (a := Action.Init) (fun _ _ => by simp [Init]) (fun i j hi hj => hss i j ⟨hi, hj⟩)
  have o1 : Once rules es newskV_0_ := sapic_once hl hes o0 origin_State_
  have o2 : Once rules es newpcchannel_0_1 := sapic_once hl hes o1 origin_State_1
  have o3 : Once rules es newcuchannel_0_11 := sapic_once hl hes o2 origin_State_11
  have o4 : Once rules es newpw_0_111 := sapic_once hl hes o3 origin_State_111
  obtain ⟨a0, a1, a3, hw⟩ := h
  obtain ⟨b0, b1, b3, hw'⟩ := h'
  obtain ⟨q, σ, hs, hst, -, -, -, e, -⟩ := origin_State_1111 hes hw
  obtain ⟨q', σ', hs', hst', -, -, -, e', -⟩ := origin_State_1111 hes hw'
  have := o4 hst hst'
  rw [← e, ← e', this]

/-- The enclave before its output `<h(pw), hash(kOTP, challenge)>`: it logged `Ask(pw, challenge, fr, k)`
    before, the user logged `AskU(pw, fr)`, and `pw` is the password. -/
theorem enc_hash_ctx {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_1111111111212111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)))) :
    (∃ j, j < u ∧ ActionAt (build es) j (LAction.user (Action.Ask a3 a6 a8 a10))) ∧
    (∃ t3, ActionAt (build es) t3 (LAction.user (Action.AskU a3 a8))) ∧ PW es a3 := by
  have hpw := pv_State_1111111111212111111111111111 hes h
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_1111111111212111111111111111 hes h
  obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w, -, hau⟩ := au_State_111111111121211111111111111 hes h1
  refine ⟨⟨_, by omega, act_of_step trace_disjoint hst
    (a := Action.Ask σ.«pw.1» σ.«challenge.2» σ.«fr.2» σ.«shared_k.2»)
    (by simp [eventAskpwchallengefrsharedk_0_111111111121211111111111111])⟩, hau,
    let ⟨w, _, hw⟩ := hpw; ⟨w, hw⟩⟩

/-- The server's state after its check: the Pred_Eq of the check, and the `share` it received. -/
theorem vc_ctx (hr : Restrictions (build es)) {w : Nat} {skV k signed : Bytes} (hw : VCAt es w skV k signed) :
    node "aenc" [k, node "pk" [skV]] = Tamarin.app sig "check_rep" [signed, pub "loc"] ∧
    ∃ c u', u' < w ∧ es[u']? = some (.st (.In (node "shared" [node "pair" [c, signed]]))) := by
  obtain ⟨a0, a1, a2, a3, a4, hw⟩ := hw
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := origin_State_1111111111111111 hes hw
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst
    (a := Action.Pred_Eq aenc(σ.«shared_k.1», pk(σ.«skV.1»)) (check_rep(σ.«signed.1», pub "loc")))
    (by simp [ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111]))
  simp only [app_aenc, app_pk] at heq
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst rfl
  obtain ⟨w', hw', u3, hu3, h3⟩ := sh_State_111111111111111 hes h2
  exact ⟨heq, _, u3, by omega, h3⟩

/-- `in(hashed)`: the message the server received. -/
theorem acc_in {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user
      (Fact.State_111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.In a5)) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_111111111111111111111111111111 hes h
  obtain ⟨u2, hu2, h2, -⟩ := prem1_linear hst rfl
  exact ⟨u2, by omega, h2⟩

/-- The server's state before `event Accept(pw, challenge)`: the received `hashed` is
    `<h(pw), hash(kOTP, challenge)>`. -/
theorem acc_ctx (hr : Restrictions (build es)) {u : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Bytes}
    (h : es[u]? = some (.st (.user
      (Fact.State_1111111111111111111111111111111 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)))) :
    ∃ u', u' < u ∧ es[u']? = some (.st (.In (node "pair" [node "h" [a8], node "hash" [a6, a0]]))) := by
  obtain ⟨p, σ, hs, hst, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    origin_State_1111111111111111111111111111111 hes h
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst
    (a := Action.Pred_Eq σ.«hashed.1» ⟪h(σ.«pw.1»), hash(σ.«kOTP.1», σ.«challenge.1»)⟫)
    (by simp [ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111]))
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨u2, hu2, h2⟩ := acc_in hes h1
  refine ⟨u2, by omega, ?_⟩
  rw [heq] at h2
  simpa only [Tamarin.tuple, app_pair, app_node' (f := "h") (by decide), app_node' (f := "hash") (by decide)] using h2

end Base

/-! ### The invariant -/

/-- What the attacker cannot take apart: `pk(…)`, `h(…)`, `hash(…)` and a stuck `dscode(…)` (no
    equation extracts their arguments), `aenc(m, pk(skV))`, and `senc(m, k)` under an enclave's key. -/
def Hide (es : List (Entry Fact Action)) (f : String) (args : List Bytes) : Prop :=
  f = "pk" ∨ f = "h" ∨ f = "hash" ∨ f = "dscode" ∨
    (f = "aenc" ∧ ∃ m sk, args = [m, node "pk" [sk]] ∧ VKey es sk) ∨
    (f = "senc" ∧ ∃ m k, args = [m, k] ∧ EKey es k)

/-- The enclave logged `Ask(pw, b, fr, k)` before position `n`, with `AskU(pw, fr)` and `pw` the password. -/
def AskOk (es : List (Entry Fact Action)) (n : Nat) (b : Bytes) : Prop :=
  ∃ j pw fr k, j < n ∧ ActionAt (build es) j (LAction.user (Action.Ask pw b fr k)) ∧
    (∃ t3, ActionAt (build es) t3 (LAction.user (Action.AskU pw fr))) ∧ PW es pw

/-- The property of a visible subterm `s` of what the attacker knows at a prefix of length `n`. -/
def Ok (es : List (Entry Fact Action)) (n : Nat) (s : Bytes) : Prop :=
  NotSec es s ∧
  (∀ m, s = node "rep" [m, pub "loc"] → ∃ k p, m = node "aenc" [k, p] ∧ EKey es k) ∧
  (∀ a b, s = node "hash" [a, b] → Chal es b → AskOk es n b) ∧
  (∀ args, s ≠ node "check_rep" args)

abbrev Inv (es : List (Entry Fact Action)) (n : Nat) : Bytes → Prop := VisInv (Hide es) (Ok es n)

theorem Ok.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {s : Bytes} (h : Ok es n s) : Ok es n' s :=
  ⟨h.1, h.2.1, fun a b hs hc => let ⟨j, pw, fr, k, hj, ha⟩ := h.2.2.1 a b hs hc; ⟨j, pw, fr, k, by omega, ha⟩, h.2.2.2⟩

theorem ok_node {es : List (Entry Fact Action)} (hes : ReachableE rules es) {n : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "rep") (hc : f ≠ "check_rep")
    (hh : ∀ a b, node f args = node "hash" [a, b] → Chal es b → AskOk es n b) : Ok es n (node f args) :=
  ⟨notSec_node hes, fun m hm => absurd (node_inj hm).1 hf, hh, fun args' he => absurd (node_inj he).1 hc⟩

theorem ok_plain {es : List (Entry Fact Action)} (hes : ReachableE rules es) {n : Nat} {f : String} {args : List Bytes}
    (hf : f ≠ "rep" ∧ f ≠ "check_rep" ∧ f ≠ "hash") : Ok es n (node f args) :=
  ok_node hes hf.1 hf.2.1 (fun _ _ he => absurd (node_inj he).1 hf.2.2)

theorem ok_atom {es : List (Entry Fact Action)} {n : Nat} {b : Bytes} (hb : b.view? AppF = none) (h : NotSec es b) :
    Ok es n b :=
  ⟨h, fun m hm => (by rw [hm, node_view] at hb; cases hb), fun a b' hm => (by rw [hm, node_view] at hb; cases hb),
   fun args hm => (by rw [hm, node_view] at hb; cases hb)⟩

/-- **Applying a symbol other than `rep` keeps the invariant**, if it is `check_rep` only where it
    reduces, a node satisfies `Ok` (`hnode`), and encryptions hide their arguments only under keys
    that are not visible. -/
theorem visInv_app_gen {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hnode : sig.reduces f args = false → Ok es n (node f args))
    (hadec : ∀ m k, VisInv (Hide es) (Ok es n) k → ¬ Hide es "aenc" [m, node "pk" [k]])
    (hsdec : ∀ m k, VisInv (Hide es) (Ok es n) k → ¬ Hide es "senc" [m, k])
    (h : ∀ a ∈ args, VisInv (Hide es) (Ok es n) a) : VisInv (Hide es) (Ok es n) (Tamarin.app sig f args) := by
  have nh : ∀ c xs, c ∈ ["pair", "rep", "cde", "scode", "shared", "sko"] → ¬ Hide es c xs := by
    intro c xs hc hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hH with h1 | h1 | h1 | h1 | ⟨h1, -⟩ | ⟨h1, -⟩ <;> subst h1 <;> simp at hc
  rcases app_cases f args with ⟨hred, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]; exact visInv_node (hnode hred) (fun _ => h)
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]; exact (h (node "aenc" [m, node "pk" [k]]) (by simp)).arg (hadec m k (h k (by simp))) (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2k hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "cde" [m]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "scode" [m]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "shared" [m]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, rfl, hb⟩ := rewrite_transp hrw
      rw [hb]; exact (h (node "sko" [m]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2 hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (nh _ _ (by simp)) (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]; exact (h (node "senc" [m, k]) (by simp)).arg (hsdec m k (h k (by simp))) (by simp)

theorem hide_aenc {es : List (Entry Fact Action)} {n : Nat} {m k : Bytes} (hk : Ok es n k) :
    ¬ Hide es "aenc" [m, node "pk" [k]] := by
  rintro (h | h | h | h | ⟨-, m', sk, he, hv⟩ | ⟨h, -⟩)
  all_goals try (simp at h; done)
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, he⟩ := he
  obtain ⟨-, he⟩ := node_inj he
  simp only [List.cons.injEq, and_true] at he
  exact hk.1.1 (by rw [he]; exact hv)

theorem hide_senc {es : List (Entry Fact Action)} {n : Nat} {m k : Bytes} (hk : Ok es n k) :
    ¬ Hide es "senc" [m, k] := by
  rintro (h | h | h | h | ⟨h, -⟩ | ⟨-, m', k', he, hv⟩)
  all_goals try (simp at h; done)
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨-, rfl⟩ := he
  exact hk.1.2.1 hv

theorem hide_senc_of {es : List (Entry Fact Action)} {m k : Bytes} (h : EKey es k) : Hide es "senc" [m, k] :=
  .inr (.inr (.inr (.inr (.inr ⟨rfl, _, _, rfl, h⟩))))

/-- **A server that passed its check holds an enclave's session key** (given the invariant for the
    `share` it received). -/
theorem vc_ekey {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hr : Restrictions (build es))
    {n w : Nat} {skV k signed : Bytes} (hw : VCAt es w skV k signed)
    (hknown : ∀ u m, u < w → es[u]? = some (.st (.In m)) → Inv es n m) : EKey es k := by
  obtain ⟨heq, c, u, hu, h⟩ := vc_ctx hes hr hw
  have hin := hknown u _ hu h
  have hsg := ((hin.arg (by rintro (h | h | h | h | ⟨h, -⟩ | ⟨h, -⟩) <;> simp at h) (a := node "pair" [c, signed])
    (by simp)).arg (by rintro (h | h | h | h | ⟨h, -⟩ | ⟨h, -⟩) <;> simp at h) (a := signed) (by simp)).self
  rcases app_check_rep signed (pub "loc") with hc | ⟨m', hrep, he⟩
  · rw [hc] at heq; exact absurd (node_inj heq).1 (by decide)
  · rw [he] at heq
    obtain ⟨k', p, hk, hek⟩ := hsg.2.1 m' hrep
    rw [← heq] at hk
    obtain ⟨-, hk⟩ := node_inj hk
    simp only [List.cons.injEq, and_true] at hk
    rw [hk.1]; exact hek

theorem hide_pair' {es : List (Entry Fact Action)} (x y : Bytes) : ¬ Hide es "pair" [x, y] := by
  rintro (h | h | h | h | ⟨h, -⟩ | ⟨h, -⟩) <;> simp at h

/-- **What the attacker knows at every prefix `pre` of a trace has the invariant**, with its `Ask`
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
  have plain : ∀ {f : String} {args : List Bytes}, f ≠ "rep" ∧ f ≠ "check_rep" ∧ f ≠ "hash" →
      Hide es f args → Inv es pre.length (node f args) :=
    fun hf hH => visInv_node (ok_plain hes hf) (fun h => absurd hH h)
  have fresh_inv : ∀ {r : Rule Fact Action} {b : Bytes}, FreshOf es r b → 0 < r.nFresh →
      r.name ≠ newskV_0_.name → r.name ≠ newsharedk_0_111111111121211.name →
      r.name ≠ newchallenge_0_11111111111111111111111111.name → Inv es pre.length b :=
    fun hf h0 h1 h2 h3 => visInv_atom (fresh_atom' hes hf) (ok_atom (fresh_atom' hes hf) (notSec_fresh hes hf h0 h1 h2 h3))
  refine Bytes.AttackerKnows.induction (Inv es pre.length) b (build pre) (fun x hx => ?_)
    (fun x hx => ?_) hk
  · rcases whole_cases hx with ⟨l, rfl⟩ | happ
    · exact visInv_atom (bytes_disjoint.app_lit l) (ok_atom (bytes_disjoint.app_lit l) (notSec_lit hes l))
    · rcases happ with ⟨f, args, hc, rfl, hargs⟩ | ⟨hms, -⟩ | ⟨s, hs, -⟩
      · have hpub := Semantics.Signature.isPublic_of_canApply hc
        have hfr : f ≠ "rep" := by rintro rfl; rw [rep_priv] at hpub; cases hpub
        refine visInv_app_gen (fun hred => ok_node hes hfr ?_ (fun a b he hcb => ?_))
          (fun m k hk => hide_aenc hk.self) (fun m k hk => hide_senc hk.self) hargs
        · rintro rfl
          have : sig.reduces "check_rep" args = true := by
            simp only [Semantics.Signature.canApply, check_rep_destr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
            exact hc.2
          rw [this] at hred; cases hred
        · obtain ⟨-, rfl⟩ := node_inj he
          exact absurd hcb (hargs b (by simp)).self.1.2.2
      · rw [sig_multiset] at hms; cases hms
      · simp [sig_ac] at hs
  · obtain ⟨n, hn, hnet⟩ := net_of_base hp hx
    rcases net_origin hes hnet with ⟨pre', s, hpfx, -, rfl⟩ | ⟨pre', r, σ, hs, o, ho, hst, ho', hpos⟩
    · exact visInv_atom (bytes_disjoint.app_rnd _ _) (ok_atom (bytes_disjoint.app_rnd _ _) (notSec_rand hes hpfx))
    · subst ho'
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, eventKeyskV_0_1111111, p_0_111111111, p_1_111111111, p_0_1111111111, server_0_11111111111, inshare_0_111111111111, letcyphersigneddsharedshare_0_1111111111111, letcyphersigneddsharedshare_1_1111111111111, letsharedkadeccypherskV_0_11111111111111, letsharedkadeccypherskV_1_11111111111111, letsharedkadeccypherskV_2_11111111111111, ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111, ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111, eventSessionVpkskVsharedk_0_1111111111111111, newcode_0_11111111111111111, outpcchannelcode_0_111111111111111111, outpcchannelcode_1_111111111111111111, insccypher_0_1111111111111111111, letcodebsdecdscodesccyphersharedk_0_11111111111111111111, letcodebsdecdscodesccyphersharedk_1_11111111111111111111, letcodebsdecdscodesccyphersharedk_2_11111111111111111111, ifcodebcode_0_111111111111111111111, ifcodebcode_1_111111111111111111111, eventProvScode_0_1111111111111111111111, newkOTP_0_11111111111111111111111, p_0_1111111111111111111111111, p_1_1111111111111111111111111, newchallenge_0_11111111111111111111111111, eventChallchallengesharedk_0_111111111111111111111111111, inhashed_0_11111111111111111111111111111, ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111, ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111, eventAcceptpwchallenge_0_1111111111111111111111111111111, p_0_11111111111111111111111111111111, p_0_1111111111111111111111111111112, p_0_1111111111111111111112, p_0_1111111111111112, p_0_11111111112, p_1_11111111112, p_0_111111111121, user_0_1111111111211, inpcchannelcode_0_11111111112111, inpcchannelcode_1_11111111112111, eventProvUcode_0_111111111121111, p_0_11111111112111111, p_1_11111111112111111, newfr_0_111111111121111111, eventAskUpwfr_0_1111111111211111111, outcuchannelpwfr_0_11111111112111111111, outcuchannelpwfr_1_11111111112111111111, p_0_111111111121111111111, p_0_1111111111212, p_1_1111111111212, enclave_0_11111111112121, newsharedk_0_111111111121211, eventSessionPpkskVsharedk_0_1111111111212111, incdcode_0_111111111121211111, eventProvEdcdecdcode_0_1111111111212111111, inskosenc_0_111111111121211111111, letkOTPsdecdskoskosencsharedk_0_1111111111212111111111, letkOTPsdecdskoskosencsharedk_1_1111111111212111111111, letkOTPsdecdskoskosencsharedk_2_1111111111212111111111, p_0_11111111112121111111111, p_1_11111111112121111111111, incuchannelpwfr_0_111111111121211111111111, incuchannelpwfr_1_111111111121211111111111, incypher_0_1111111111212111111111111, letchallengesdeccyphersharedk_0_11111111112121111111111111, letchallengesdeccyphersharedk_1_11111111112121111111111111, letchallengesdeccyphersharedk_2_11111111112121111111111111, eventAskpwchallengefrsharedk_0_111111111121211111111111111, p_0_11111111112121111111111111111] at ho; done)
      · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `loc ≠ 'loc'`
        simp only [ReportRule, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
        have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
        have hxl := known_in (by omega) hin
        simp only [Tamarin.tuple, app_pair] at hxl
        have hloc : σ.loc ≠ pub "loc" :=
          hr.1 _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 σ.loc) (by simp [ReportRule]))
        simp only [ReportRule, List.getElem_cons_zero, app_rep]
        refine visInv_node ⟨notSec_node hes, fun m hm => ?_, fun a b he => absurd (node_inj he).1 (by decide),
          fun args he => absurd (node_inj he).1 (by decide)⟩ (fun _ a ha => ?_)
        · obtain ⟨-, hargs⟩ := node_inj hm
          simp only [List.cons.injEq, and_true] at hargs
          exact absurd hargs.2 hloc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hxl.arg (hide_pair' _ _) (by simp)
          · exact hxl.arg (hide_pair' _ _) (by simp)
      · -- the password `pw`
        simp only [outpw_0_111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, -, hw⟩ := pv_State_111111 hes h1
        simp only [outpw_0_111111, List.getElem_cons_zero]
        exact fresh_inv (fresh_of_pw hes hw) (by decide) (by decide) (by decide) (by decide)
      · -- `pk(skV)`, whose argument is hidden
        simp only [outpkskV_0_11111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        simp only [outpkskV_0_11111111, List.getElem_cons_zero, app_pk]
        exact plain (by decide) (.inl rfl)
      · -- the server's `sko(senc(kOTP, shared_k))`, under the enclave's key it checked
        simp only [outskosenckOTPsharedk_0_111111111111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outskosenckOTPsharedk_0_111111111111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vv_State_111111111111111111111111 hes h1
        have hek := vc_ekey hes hr hvc (n := pre.length) (fun u m hu hm => known_in (by omega) hm)
        simp only [outskosenckOTPsharedk_0_111111111111111111111111, List.getElem_cons_zero,
          app_node' (f := "sko") (by decide), app_senc]
        refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact plain (by decide) (hide_senc_of hek)
      · -- the server's `senc(challenge, shared_k)`, under the enclave's key it checked
        simp only [outsencchallengesharedk_0_1111111111111111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outsencchallengesharedk_0_1111111111111111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, hw, hvc⟩ := vv_State_1111111111111111111111111111 hes h1
        have hek := vc_ekey hes hr hvc (n := pre.length) (fun u m hu hm => known_in (by omega) hm)
        simp only [outsencchallengesharedk_0_1111111111111111111111111111, List.getElem_cons_zero, app_senc]
        exact plain (by decide) (hide_senc_of hek)
      · -- the user's `cde(code)`, for the `code` received on the private channel `pc`
        simp only [outcdecode_0_1111111111211111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w, -, u2, c, hu2, h2⟩ := co_State_1111111111211111 hes h1
        have hcode : Inv es pre.length σ.«code.2» := by
          rcases origin_Message hes h2 with ⟨p', σ', hs', hst', -, -, e1⟩ | ⟨p', σ', hs', hst', -, -, e1⟩
          · obtain ⟨u3, -, h3, -⟩ := prem0_linear hst' rfl
            obtain ⟨q, σq, hsq, hstq, -, ec, -⟩ := origin_State_111111111111111111 hes h3
            rw [← e1, ← ec]
            have hf : FreshOf es newcode_0_11111111111111111
                (newcode_0_11111111111111111.«code.1» (freshVec q.length newcode_0_11111111111111111.nFresh)) := by
              refine ⟨q, σq, hsq, hstq, ?_⟩
              dsimp only [newcode_0_11111111111111111.«code.1»]; exact freshVec_get _ _ 0 (by decide)
            exact fresh_inv hf (by decide) (by decide) (by decide) (by decide)
          · obtain ⟨u3, -, h3, -⟩ := prem0_linear hst' rfl
            obtain ⟨w1, -, hw1⟩ := pv_State_11111111112111111111 hes h3
            obtain ⟨w2, -, hw2⟩ := frv_State_11111111112111111111 hes h3
            rw [← e1]
            simp only [Tamarin.tuple, app_pair]
            refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact fresh_inv (fresh_of_pw hes hw1) (by decide) (by decide) (by decide) (by decide)
            · exact fresh_inv hw2 (by decide) (by decide) (by decide) (by decide)
        simp only [outcdecode_0_1111111111211111, List.getElem_cons_zero, app_node' (f := "cde") (by decide)]
        exact visInv_node (ok_plain hes (by decide)) (fun _ a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hcode)
      · -- the enclave's `shared(<aenc(k, pk(skV)), rep(aenc(k, pk(skV)), 'loc')>)`
        simp only [outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, List.length_cons,
          List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, -, hk⟩ := ekv_State_11111111112121111 hes h1
        obtain ⟨w2, -, hs⟩ := vkv_State_11111111112121111 hes h1
        have haenc : Inv es pre.length (node "aenc" [σ.«shared_k.2», node "pk" [σ.«skV.1»]]) :=
          plain (by decide) (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, _, rfl, ⟨_, hs⟩⟩)))))
        simp only [outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, List.getElem_cons_zero,
          Tamarin.tuple, app_pair, app_shared, app_aenc, app_pk, app_rep]
        refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact haenc
        · refine visInv_node ⟨notSec_node hes, fun m hm => ?_, fun a b he => absurd (node_inj he).1 (by decide),
            fun args he => absurd (node_inj he).1 (by decide)⟩ (fun _ a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true] at hargs
            exact ⟨σ.«shared_k.2», node "pk" [σ.«skV.1»], hargs.symm, _, hk⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact haenc
            · exact visInv_atom (bytes_disjoint.app_lit _) (ok_atom (bytes_disjoint.app_lit _) (notSec_lit hes _))
      · -- the enclave's `dscode(senc(dcde(cdcode), k))`, under its secret key
        simp only [outdscodesencdcdecdcodesharedk_0_11111111112121111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨w1, -, hk⟩ := ekv_State_11111111112121111111 hes h1
        simp only [outdscodesencdcdecdcodesharedk_0_11111111112121111111, List.getElem_cons_zero, app_senc]
        refine visInv_app_gen (fun _ => ok_plain hes (by decide)) (fun m k hk => hide_aenc hk.self)
          (fun m k hk => hide_senc hk.self) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact plain (by decide) (hide_senc_of ⟨_, hk⟩)
      · -- the enclave's `<h(pw), hash(kOTP, challenge)>` after its `Ask`
        simp only [outhpwhashkOTPchallenge_0_1111111111212111111111111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outhpwhashkOTPchallenge_0_1111111111212111111111111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨⟨j, hj, hask⟩, hasku, hpw⟩ := enc_hash_ctx hes h1
        simp only [outhpwhashkOTPchallenge_0_1111111111212111111111111111, List.getElem_cons_zero, Tamarin.tuple,
          app_pair, app_node' (f := "h") (by decide), app_node' (f := "hash") (by decide)]
        refine visInv_node (ok_plain hes (by decide)) (fun _ a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact plain (by decide) (.inr (.inl rfl))
        · refine visInv_node (ok_node hes (by decide) (by decide) (fun a b he _ => ?_))
            (fun h => absurd (.inr (.inr (.inl rfl))) h)
          obtain ⟨-, he⟩ := node_inj he
          simp only [List.cons.injEq, and_true] at he
          rw [← he.2]
          exact ⟨j, _, _, _, by omega, hask, hasku, hpw⟩

/-- **`valid`**: `Accept(pw, ch)` follows the server's check `hashed = <h(pw), hash(kOTP, ch)>` on a
    received `hashed`; `hash(kOTP, ch)` for the server's secret challenge `ch` is the enclave's output
    after `Ask(pw', ch, fr, k)`, with the user's `AskU(pw', fr)`; there is one password, so `pw' = pw`. -/
theorem valid_proof : valid := by
  intro tr hreach hlin hr t1 pw ch hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hreach
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, outpw_0_111111, eventKeyskV_0_1111111, outpkskV_0_11111111, p_0_111111111, p_1_111111111, p_0_1111111111, server_0_11111111111, inshare_0_111111111111, letcyphersigneddsharedshare_0_1111111111111, letcyphersigneddsharedshare_1_1111111111111, letsharedkadeccypherskV_0_11111111111111, letsharedkadeccypherskV_1_11111111111111, letsharedkadeccypherskV_2_11111111111111, ifaencsharedkpkskVcheckrepsignedloc_0_111111111111111, ifaencsharedkpkskVcheckrepsignedloc_1_111111111111111, eventSessionVpkskVsharedk_0_1111111111111111, newcode_0_11111111111111111, outpcchannelcode_0_111111111111111111, outpcchannelcode_1_111111111111111111, insccypher_0_1111111111111111111, letcodebsdecdscodesccyphersharedk_0_11111111111111111111, letcodebsdecdscodesccyphersharedk_1_11111111111111111111, letcodebsdecdscodesccyphersharedk_2_11111111111111111111, ifcodebcode_0_111111111111111111111, ifcodebcode_1_111111111111111111111, eventProvScode_0_1111111111111111111111, newkOTP_0_11111111111111111111111, outskosenckOTPsharedk_0_111111111111111111111111, p_0_1111111111111111111111111, p_1_1111111111111111111111111, newchallenge_0_11111111111111111111111111, eventChallchallengesharedk_0_111111111111111111111111111, outsencchallengesharedk_0_1111111111111111111111111111, inhashed_0_11111111111111111111111111111, ifhashedhpwhashkOTPchallenge_0_111111111111111111111111111111, ifhashedhpwhashkOTPchallenge_1_111111111111111111111111111111, p_0_11111111111111111111111111111111, p_0_1111111111111111111111111111112, p_0_1111111111111111111112, p_0_1111111111111112, p_0_11111111112, p_1_11111111112, p_0_111111111121, user_0_1111111111211, inpcchannelcode_0_11111111112111, inpcchannelcode_1_11111111112111, eventProvUcode_0_111111111121111, outcdecode_0_1111111111211111, p_0_11111111112111111, p_1_11111111112111111, newfr_0_111111111121111111, eventAskUpwfr_0_1111111111211111111, outcuchannelpwfr_0_11111111112111111111, outcuchannelpwfr_1_11111111112111111111, p_0_111111111121111111111, p_0_1111111111212, p_1_1111111111212, enclave_0_11111111112121, newsharedk_0_111111111121211, eventSessionPpkskVsharedk_0_1111111111212111, outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_11111111112121111, incdcode_0_111111111121211111, eventProvEdcdecdcode_0_1111111111212111111, outdscodesencdcdecdcodesharedk_0_11111111112121111111, inskosenc_0_111111111121211111111, letkOTPsdecdskoskosencsharedk_0_1111111111212111111111, letkOTPsdecdskoskosencsharedk_1_1111111111212111111111, letkOTPsdecdskoskosencsharedk_2_1111111111212111111111, p_0_11111111112121111111111, p_1_11111111112121111111111, incuchannelpwfr_0_111111111121211111111111, incuchannelpwfr_1_111111111121211111111111, incypher_0_1111111111212111111111111, letchallengesdeccyphersharedk_0_11111111112121111111111111, letchallengesdeccyphersharedk_1_11111111112121111111111111, letchallengesdeccyphersharedk_2_11111111112121111111111111, eventAskpwchallengefrsharedk_0_111111111121211111111111111, outhpwhashkOTPchallenge_0_1111111111212111111111111111, p_0_11111111112121111111111111111] at hm; done)
  simp only [eventAcceptpwchallenge_0_1111111111111111111111111111111, List.mem_singleton, Action.Accept.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨w1, -, hpws⟩ := pv_State_1111111111111111111111111111111 hes h1
  obtain ⟨w2, -, hch⟩ := chv_State_1111111111111111111111111111111 hes h1
  obtain ⟨u2, hu2, h2⟩ := acc_ctx hes hr h1
  obtain ⟨pre', hpfx, hpos', hk, -⟩ := in_origin hes h2
  have hinv := knows_ok hes hl hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  have hhash := (hinv.arg (hide_pair' _ _) (a := node "hash" [σ.«kOTP.1», σ.«challenge.1»]) (by simp)).self
  obtain ⟨j, pw', fr, k, hj, hask, ⟨t3, hasku⟩, ⟨w3, hpw'⟩⟩ := hhash.2.2.1 _ _ rfl ⟨w2, hch⟩
  obtain rfl := pw_unique hes hl hr.2.2.2.1 hpw' hpws
  exact ⟨j, t3, fr, k, ⟨hask, hasku⟩, by simp only [eventAcceptpwchallenge_0_1111111111111111111111111111111] at *; omega⟩

end Valid

end OTP
