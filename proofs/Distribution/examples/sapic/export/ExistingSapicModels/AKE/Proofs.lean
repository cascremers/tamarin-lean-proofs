/-
  Design document §14 items 31 and 34, D148: `sanity3` of
  `examples/sapic/export/ExistingSapicModels/AKE.spthy` (`feature-locations/AKE.spthy` with
  `dest-pairing` and `dest-asymmetric-encryption`), on Tamarin's translation of the processes, without
  hypotheses.

  The proof is that of `Distribution/examples/sapic/fast/feature_locations/AKE/Proofs.lean` (see there). With `adec` a destructor,
  the verifier's `let k = adec(cypher, skV)` is a pattern match: it continues only for
  `cypher = aenc(k, pk(skV))`. The check `cypher = check_rep(signed, <'loc', pk(skV)>)` gives
  `signed = rep(aenc(k', pk(skV)), <'loc', pk(skV)>)` with `SessionP(pk(skV), k')` before, so `k = k'`.
-/
import Distribution.examples.sapic.export.ExistingSapicModels.AKE.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicXKit

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX
open Tamarin.Notation

namespace AKE

#tamarin_disjointness

#sapic_origin_kit

/-! ## Terms -/

theorem sig_rules_eq : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩,
      ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩,
      ⟨.app "first" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl

/-- The equations: pairs, `adec`, `first`, and the reports' `check_rep` and `get_rep`. -/
theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ ∨
    r = ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩ ∨
    r = ⟨.app "first" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩ := by
  rw [sig_rules_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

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

/-- An equation that rewrites `f(args)` makes `sig.reduces f args` true. -/
theorem reduces_of {r : Semantics.RRule} (hr : r ∈ sig.rules) {f : String} {args : List Bytes} {b : Bytes}
    (h : r.rewrite? f args = some b) : sig.reduces f args = true := by
  unfold Semantics.Signature.reduces
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => rw [List.findSome?_eq_none_iff] at hfs; rw [hfs r hr] at h; cases h
  | some _ => rfl

/-- The symbols the attacker may apply: the public ones (not the private `rep`). -/
theorem name_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f ∈ ["adec", "aenc", "check_rep", "first", "fst", "get_rep", "pair", "pk", "report", "snd"] := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  simp only [Semantics.Signature.isPublic, sig, Semantics.Signature.merge, Semantics.Signature.pairing, List.any_eq_true] at hp
  obtain ⟨s, hs, hsn⟩ := hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsn
  simp only [Semantics.Signature.destPairing, List.filter_nil, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_filter] at hs
  rcases hs with hs | ⟨hs, -⟩
  · rcases hs with rfl | rfl | rfl <;> simp_all
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- No roles are needed here; `rewrite_transp2k` and `rewrite_transp2` are stated in a section with
    an `AppRoles` instance. -/
local instance : AppRoles := { role := fun _ => none }

theorem root_ne {r : Semantics.RRule} {g f : String} {ps : List Semantics.EquationTerm} {args : List Bytes} {b : Bytes}
    (hl : r.lhs = .app g ps) (h : r.rewrite? f args = some b) (hne : g ≠ f) : False :=
  hne (rewrite_root hl h)

/-- `check_rep(r, l)` reduces exactly for a report `r = rep(m, l)`, to `m`; otherwise it is stuck. -/
theorem app_check_rep (r l : Bytes) :
    (sig.reduces "check_rep" [r, l] = false ∧ Tamarin.app sig "check_rep" [r, l] = node "check_rep" [r, l]) ∨
    (∃ m, r = node "rep" [m, l] ∧ Tamarin.app sig "check_rep" [r, l] = m) := by
  rcases app_cases "check_rep" [r, l] with h | ⟨q, hq, hrw⟩
  · exact .inl h
  · right
    rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw (by decide)).elim)
    obtain ⟨m, y, he, hb⟩ := rewrite_transp2k hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, rfl, hb⟩

/-- A symbol without an equation at its root builds a node. -/
theorem app_node' {f : String} (hf : f ∉ ["fst", "snd", "adec", "check_rep", "first", "get_rep"])
    (xs : List Bytes) : Tamarin.app sig f xs = node f xs := by
  rcases app_cases f xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · exfalso
    rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; subst this; simp at hf

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs := app_node' (by decide) xs
theorem app_rep (xs : List Bytes) : Tamarin.app sig "rep" xs = node "rep" xs := app_node' (by decide) xs
theorem app_aenc (xs : List Bytes) : Tamarin.app sig "aenc" xs = node "aenc" xs := app_node' (by decide) xs
theorem app_pk (xs : List Bytes) : Tamarin.app sig "pk" xs = node "pk" xs := app_node' (by decide) xs

/-- `first(<a, b>) = a`. -/
theorem app_first (a b : Bytes) : Tamarin.app sig "first" [node "pair" [a, b]] = a := by
  have hrw : Semantics.RRule.rewrite? ⟨.app "first" [.app "pair" [.var 0, .var 1]], .var 0⟩ "first" [node "pair" [a, b]] = some a := by
    simp [Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, node_view, instEquationTerm, List.lookup]
  have hmem : (⟨.app "first" [.app "pair" [.var 0, .var 1]], .var 0⟩ : Semantics.RRule) ∈ sig.rules := by
    rw [sig_rules_eq]; simp
  rcases app_cases "first" [node "pair" [a, b]] with ⟨hred, -⟩ | ⟨q, hq, hrw'⟩
  · rw [reduces_of hmem hrw] at hred; cases hred
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw' (by decide)).elim)
    exact ((rewrite_proj_pair hrw').1 rfl)

/-- `adec(aenc(m, pk(k)), k) = m`. -/
theorem app_adec (m k : Bytes) : Tamarin.app sig "adec" [node "aenc" [m, node "pk" [k]], k] = m := by
  have hrw : Semantics.RRule.rewrite? ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ "adec"
      [node "aenc" [m, node "pk" [k]], k] = some m := by
    simp [Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, node_view, instEquationTerm, List.lookup]
  have hmem : (⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ : Semantics.RRule) ∈ sig.rules := by
    rw [sig_rules_eq]; simp
  rcases app_cases "adec" [node "aenc" [m, node "pk" [k]], k] with ⟨hred, -⟩ | ⟨q, hq, hrw'⟩
  · rw [reduces_of hmem hrw] at hred; cases hred
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (root_ne rfl hrw' (by decide)).elim)
    obtain ⟨m', k', he, hb⟩ := rewrite_adec hrw'
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨-, hargs⟩ := node_inj he.1
    simp only [List.cons.injEq] at hargs
    rw [hb, ← hargs.1]

/-- A fresh value. -/
theorem fresh_atom (t : Nat) : (freshVec t 1)[0].view? AppF = none := by
  rw [freshVec_get _ _ 0 (by decide)]; exact bytes_disjoint.app_rnd _ _

/-! ## The attacker's knowledge -/

/-- A report `rep(m, <'loc', y>)` is `rep(aenc(k, y), <'loc', y>)` with `SessionP(y, k)` logged before
    position `n`, and no destructor `check_rep` is stuck. -/
def RepOk (es : List (Entry Fact Action)) (n : Nat) (s : Bytes) : Prop :=
  (∀ m y, s = node "rep" [m, node "pair" [pub "loc", y]] →
    ∃ k, m = node "aenc" [k, y] ∧ ∃ j, j < n ∧ ActionAt (build es) j (LAction.user (Action.SessionP y k))) ∧
  (∀ args, s ≠ node "check_rep" args)

theorem RepOk.mono {es : List (Entry Fact Action)} {n n' : Nat} (hn : n ≤ n') {s : Bytes} (h : RepOk es n s) :
    RepOk es n' s :=
  ⟨fun m y hm => let ⟨k, hk, j, hj, ha⟩ := h.1 m y hm; ⟨k, hk, j, by omega, ha⟩, h.2⟩

theorem repOk_atom {es : List (Entry Fact Action)} {n : Nat} {b : Bytes} (hb : b.view? AppF = none) :
    AllSub (RepOk es n) b :=
  allSub_atom hb ⟨fun m y h => (by rw [h, node_view] at hb; cases hb),
    fun args h => (by rw [h, node_view] at hb; cases hb)⟩

/-- A node of a symbol other than `rep` and `check_rep`. -/
theorem allSub_plain {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hf : f = "pair" ∨ f = "aenc" ∨ f = "pk") (h : ∀ a ∈ args, AllSub (RepOk es n) a) :
    AllSub (RepOk es n) (node f args) :=
  allSub_node (by rcases hf with rfl | rfl | rfl <;> decide)
    ⟨fun m y hm => by rcases hf with rfl | rfl | rfl <;> exact absurd (node_inj hm).1 (by decide),
     fun args' he => by rcases hf with rfl | rfl | rfl <;> exact absurd (node_inj he).1 (by decide)⟩ h

/-- **The attacker's rules keep `RepOk`**: it cannot apply `rep`, it applies `check_rep` only where
    it reduces, and an equation gives a subterm of an argument. -/
theorem repOk_app {es : List (Entry Fact Action)} {n : Nat} {f : String} {args : List Bytes}
    (hc : sig.canApply f args = true) (h : ∀ a ∈ args, AllSub (RepOk es n) a) :
    AllSub (RepOk es n) (Tamarin.app sig f args) := by
  have hf := name_of_canApply hc
  rcases app_cases f args with ⟨hred, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]
    refine allSub_node (by rintro rfl; simp at hf) ⟨fun m y hm => ?_, fun args' he' => ?_⟩ h
    · obtain ⟨rfl, -⟩ := node_inj hm; simp at hf
    · obtain ⟨rfl, -⟩ := node_inj he'
      have hd : sig.destructors.contains "check_rep" = true := by with_unfolding_all decide
      simp [Semantics.Signature.canApply, hred, hd] at hc
      exact hc.2 (by simpa using hd)
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]; exact (h (node "aenc" [m, node "pk" [k]]) (by simp)).arg (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2k hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2 hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (by simp)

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

/-- **The attacker's knowledge at every prefix `pre` of a trace with the restrictions has `RepOk`,
    with its `SessionP` events before the end of `pre`.** -/
theorem knows_repOk {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hrestr : Restrictions (build es)) :
    ∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) →
      AllSub (RepOk es pre.length) b := by
  refine knows_prefix_inductionP (fun pre hp ih b hk => ?_)
  have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) →
      AllSub (RepOk es pre.length) m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact (ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk').mono
      (fun s hs => hs.mono (by omega))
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
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, p_0_, p_0_1, p_1_1, r_0_11, inpkV_0_111, p_0_1111, p_1_1111, newk_0_11111, eventSessionPpkVk_0_111111, eventPoutputaenckpkVrepaenckpkVlocpkV_0_1111111, p_0_111111111, p_0_2, p_1_2, v_0_21, newskVskey_0_211, eventHonestPpkskVskeypubkey_0_2111, incyphersigned_0_211111, letkadeccypherskVskey_0_2111111, letkadeccypherskVskey_1_2111111, letkadeccypherskVskey_2_2111111, eventTest_0_21111111, ifcyphercheckrepsignedlocpkskVskey_0_211111111, ifcyphercheckrepsignedlocpkskVskey_1_211111111, eventVoutputaenckpkskVskeysigned_0_2111111111, eventSessionVpkskVskeyk_0_21111111111, p_0_211111111111, p_0_2111111112] at ho; done)
      · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `first(loc) ≠ 'loc'`
        simp only [ReportRule, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
        have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
        have hxl := known_in (by omega) hin
        simp only [Tamarin.tuple, app_pair] at hxl
        have hloc : first(σ.loc) ≠ pub "loc" :=
          hrestr.1 _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 first(σ.loc))
            (by simp [ReportRule]))
        simp only [ReportRule, List.getElem_cons_zero, app_rep]
        refine allSub_node (by decide) ⟨fun m y hm => ?_, fun args he => ?_⟩
          (fun a ha => ?_)
        · obtain ⟨-, hargs⟩ := node_inj hm
          simp only [List.cons.injEq, and_true] at hargs
          rw [hargs.2, app_first] at hloc
          exact absurd rfl hloc
        · exact absurd (node_inj he).1 (by decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hxl.arg (by simp)
          · exact hxl.arg (by simp)
      · -- the party at `<'loc', pkV>` outputs `<aenc(k, pkV), rep(aenc(k, pkV), <'loc', pkV>)>`
        -- after `SessionP(pkV, k)`
        simp only [outaenckpkVrepaenckpkVlocpkV_0_11111111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by
          simp [outaenckpkVrepaenckpkVlocpkV_0_11111111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, e1k, e1p⟩ := origin_State_11111111 hes h1
        obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
        obtain ⟨p2, σ2, hs2, hst2, rfl, e2k, e2p⟩ := origin_State_1111111 hes h2
        have hsp := act_of_step trace_disjoint hst2 (a := Action.SessionP σ2.«pkV.1» σ2.«k.1»)
          (by simp [eventSessionPpkVk_0_111111])
        obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
        obtain ⟨p3, σ3, hs3, hst3, rfl, e3k, e3p⟩ := origin_State_111111 hes h3
        obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst3 rfl
        obtain ⟨p4, σ4, hs4, hst4, rfl, e4p⟩ := origin_State_11111 hes h4
        obtain ⟨u5, hu5, h5⟩ := prem0_stored hst4 rfl
        obtain ⟨p5, σ5, hs5, hst5, rfl, e5p⟩ := origin_Semistate_11111 hes h5
        obtain ⟨u6, hu6, h6, -⟩ := prem0_linear hst5 rfl
        obtain ⟨p6, σ6, hs6, hst6, rfl, e6p⟩ := origin_State_1111 hes h6
        obtain ⟨u7, hu7, h7, -⟩ := prem1_linear hst6 rfl
        simp at hu1 hu2 hu3 hu4 hu5 hu6 hu7
        have hpk : AllSub (RepOk es pre.length) σ.«pkV.1» := by
          rw [← e1p, ← e2p, ← e3p, ← e4p, ← e5p, ← e6p]; exact known_in (by omega) h7
        have hk : σ.«k.1».view? AppF = none := by
          rw [← e1k, ← e2k, ← e3k]; exact fresh_atom _
        have hrem : ∃ j, j < pre.length ∧ ActionAt (build es) j (LAction.user (Action.SessionP σ.«pkV.1» σ.«k.1»)) :=
          ⟨p2.length + eventSessionPpkVk_0_111111.nFresh, by simp only [eventSessionPpkVk_0_111111] at *; omega, by rw [← e1p, ← e2p, ← e1k, ← e2k]; exact hsp⟩
        have haenc : AllSub (RepOk es pre.length) (node "aenc" [σ.«k.1», σ.«pkV.1»]) := by
          refine allSub_plain (by simp) (fun a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact repOk_atom hk
          · exact hpk
        simp only [outaenckpkVrepaenckpkVlocpkV_0_11111111, List.getElem_cons_zero, Tamarin.tuple, app_pair,
          app_rep, app_aenc]
        refine allSub_plain (by simp) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact haenc
        · refine allSub_node (by decide) ⟨fun m y hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
            (fun a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true] at hargs
            obtain ⟨-, hy⟩ := node_inj hargs.2
            simp only [List.cons.injEq, and_true, true_and] at hy
            subst hy
            exact ⟨σ.«k.1», hargs.1.symm, hrem⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact haenc
            · refine allSub_plain (by simp) (fun a ha => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact repOk_atom (bytes_disjoint.app_lit _)
              · exact hpk
      · -- the verifier outputs its public key `pk(skV)`
        simp only [outpkskVskey_0_21111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, e1⟩ := origin_State_21111 hes h1
        obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
        obtain ⟨p2, σ2, hs2, hst2, rfl, e2⟩ := origin_State_2111 hes h2
        simp only [outpkskVskey_0_21111, List.getElem_cons_zero, app_pk]
        refine allSub_plain (by simp) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        rw [← e1, ← e2]; exact repOk_atom (fresh_atom _)

/-! ## The lemma -/

/-- **`sanity3`**: `SessionV(pk(skV), k)` follows the match `cypher = aenc(k, pk(skV))` and the check
    `cypher = check_rep(signed, <'loc', pk(skV)>)` on a received `<cypher, signed>`; the attacker knew it,
    so the check is not stuck: `signed = rep(aenc(k', pk(skV)), <'loc', pk(skV)>)` with `SessionP(pk(skV), k')`
    before, and `k = k'`. -/
theorem sanity3_proof : sanity3 := by
  intro tr h _ hr pka k t1 hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, p_0_, p_0_1, p_1_1, r_0_11, inpkV_0_111, p_0_1111, p_1_1111, newk_0_11111, eventSessionPpkVk_0_111111, eventPoutputaenckpkVrepaenckpkVlocpkV_0_1111111, outaenckpkVrepaenckpkVlocpkV_0_11111111, p_0_111111111, p_0_2, p_1_2, v_0_21, newskVskey_0_211, eventHonestPpkskVskeypubkey_0_2111, outpkskVskey_0_21111, incyphersigned_0_211111, letkadeccypherskVskey_0_2111111, letkadeccypherskVskey_1_2111111, letkadeccypherskVskey_2_2111111, eventTest_0_21111111, ifcyphercheckrepsignedlocpkskVskey_0_211111111, ifcyphercheckrepsignedlocpkskVskey_1_211111111, eventVoutputaenckpkskVskeysigned_0_2111111111, p_0_211111111111, p_0_2111111112] at hm; done)
  simp only [eventSessionVpkskVskeyk_0_21111111111, List.mem_singleton, Action.SessionV.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, hst1, rfl, e1c, e1s, e1k, e1g⟩ := origin_State_21111111111 hes h1
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, e2c, e2s, e2k, e2g⟩ := origin_State_2111111111 hes h2
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst2
    (a := Action.Pred_Eq σ2.«cypher.1» (app sig "check_rep" [σ2.«signed.2», ⟪pub "loc", pk(σ2.«skV.1»)⟫]))
    (by simp [ifcyphercheckrepsignedlocpkskVskey_0_211111111]))
  obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
  obtain ⟨p3, σ3, hs3, hst3, rfl, e3c, e3s, e3k, e3g⟩ := origin_State_211111111 hes h3
  obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst3 rfl
  obtain ⟨p4, σ4, hs4, hst4, rfl, e4c, e4s, e4k, e4g⟩ := origin_State_21111111 hes h4
  obtain ⟨u5, hu5, h5, -⟩ := prem0_linear hst4 rfl
  obtain ⟨p5, σ5, hs5, hst5, rfl, e5x, e5c, e5s, e5g⟩ := origin_Let_211111101 hes h5
  obtain ⟨u6, hu6, h6, -⟩ := prem0_linear hst5 rfl
  obtain ⟨p6, σ6, hs6, hst6, rfl, e6p, e6c, e6s, e6g⟩ := origin_Let_21111111 hes h6
  obtain ⟨u7, hu7, h7, -⟩ := prem0_linear hst6 rfl
  obtain ⟨p7, σ7, hs7, hst7, rfl, e7c, e7s, e7g⟩ := origin_State_2111111 hes h7
  obtain ⟨u8, hu8, h8, -⟩ := prem1_linear hst7 rfl
  obtain ⟨pre', hpfx, hpos', hk, -⟩ := in_origin hes h8
  simp at hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8
  -- the match: `cypher = aenc(x.3, pk(x.4))`
  have hmatch : σ6.«cypher.1» = node "aenc" [σ5.«x.3», node "pk" [σ5.«x.4»]] := by
    simp only [Tamarin.tuple, app_pair, app_aenc, app_pk] at e6p
    obtain ⟨-, hargs⟩ := node_inj e6p
    simp only [List.cons.injEq, and_true] at hargs
    exact hargs.1
  have hok := knows_repOk hes hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  simp only [Tamarin.tuple, app_pair] at hok
  have hsg := hok.arg (a := σ7.«signed.2») (by simp)
  rw [e7g, e6g, e5g, e4g, e3g] at hsg
  have hcy : σ2.«cypher.1» = node "aenc" [σ5.«x.3», node "pk" [σ5.«x.4»]] := by
    rw [← hmatch, e6c, e5c, e4c, e3c]
  simp only [Tamarin.tuple, app_pair, app_pk] at heq
  rcases app_check_rep σ2.«signed.2» (node "pair" [pub "loc", node "pk" [σ2.«skV.1»]]) with ⟨-, hst'⟩ | ⟨m', hrep, he⟩
  · rw [hst', hcy] at heq
    exact absurd (node_inj heq).1 (by decide)
  · rw [he, hcy] at heq
    obtain ⟨k', hk', j, hj, hsp⟩ := hsg.self.1 m' _ hrep
    rw [← heq] at hk'
    obtain ⟨-, hargs⟩ := node_inj hk'
    simp only [List.cons.injEq, and_true] at hargs
    refine ⟨j, ?_, by simp only [eventSessionVpkskVskeyk_0_21111111111, incyphersigned_0_211111] at *; omega⟩
    rw [← e1s, ← e1k, ← e2s, ← e2k, ← e3k, ← e4k, ← e5x, hargs.1, app_pk]
    exact hsp
