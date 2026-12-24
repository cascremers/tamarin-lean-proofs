/-
  Design document §14 items 31 and 34, D148: `attested_comput` of
  `examples/sapic/fast/feature-locations/report_let_location.spthy` (`locations-report`, with the
  locations `<'loc', 'p'>` and `<'loc', 'q'>`), on Tamarin's translation of the processes, without
  hypotheses.

  The proof is that of `SapicXReportConditionProofs.lean` (see there) for the location
  `<'loc', 'p'>`: every report `rep(m, <'loc', 'p'>)` that the attacker knows has its
  `Remote(m, <'loc', 'p'>)` (the party `q` reports for `<'loc', 'q'>`, and `ReportRule` for neither
  location), and no `check_rep(…)` is stuck.
-/
import Distribution.examples.sapic.fast.feature_locations.report_let_location.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicXKit

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR Tamarin.SapicX
open Tamarin.Notation

namespace ReportLetLocation

#tamarin_disjointness

#sapic_origin_kit

/-! ## Terms -/

/-- The equations: pairs, and the reports' `check_rep` and `get_rep`. -/
theorem mem_sig_rules {r : Semantics.RRule} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩ ∨
    r = ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩ := by
  have e : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
      ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩,
      ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩,
      ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] := by with_unfolding_all rfl
  rw [e] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> simp [h]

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

/-- The symbols the attacker may apply: the public ones (not the private `rep`). -/
theorem name_of_canApply {f : String} {args : List Bytes} (h : sig.canApply f args = true) :
    f ∈ ["check_rep", "fst", "get_rep", "pair", "report", "snd"] := by
  have hp := Semantics.Signature.isPublic_of_canApply h
  simp only [Semantics.Signature.isPublic, sig, Semantics.Signature.merge, Semantics.Signature.pairing, List.any_eq_true] at hp
  obtain ⟨s, hs, hsn⟩ := hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsn
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter] at hs
  rcases hs with hs | ⟨hs, -⟩
  · rcases hs with rfl | rfl | rfl <;> simp_all
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- No roles are needed here; `rewrite_transp2k` and `rewrite_transp2` are stated in a section with
    an `AppRoles` instance. -/
local instance : AppRoles := { role := fun _ => none }

/-- `check_rep(r, l)` reduces exactly for a report `r = rep(m, l)`, to `m`; otherwise it is stuck. -/
theorem app_check_rep (r l : Bytes) :
    (sig.reduces "check_rep" [r, l] = false ∧ Tamarin.app sig "check_rep" [r, l] = node "check_rep" [r, l]) ∨
    (∃ m, r = node "rep" [m, l] ∧ Tamarin.app sig "check_rep" [r, l] = m) := by
  rcases app_cases "check_rep" [r, l] with h | ⟨q, hq, hrw⟩
  · exact .inl h
  · right
    rcases mem_sig_rules hq with rfl | rfl | rfl | rfl
    · have := rewrite_root rfl hrw; simp at this
    · have := rewrite_root rfl hrw; simp at this
    · obtain ⟨m, y, he, hb⟩ := rewrite_transp2k hrw
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨m, rfl, hb⟩
    · have := rewrite_root rfl hrw; simp at this

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs := by
  rcases app_cases "pair" xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; simp at this

theorem app_rep (xs : List Bytes) : Tamarin.app sig "rep" xs = node "rep" xs := by
  rcases app_cases "rep" xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; simp at this

/-! ## The attacker's knowledge -/

/-- `Remote(m, <'loc', 'p'>)` is logged. -/
def RemoteAt (es : List (Entry Fact Action)) (m : Bytes) : Prop :=
  ∃ j, ActionAt (build es) j (LAction.user (Action.Remote m ⟪pub "loc", pub "p"⟫))

/-- A report `rep(m, <'loc', 'p'>)` has its `Remote(m, <'loc', 'p'>)`, and no destructor `check_rep` is stuck. -/
def RepOk (es : List (Entry Fact Action)) (s : Bytes) : Prop :=
  (∀ m, s = node "rep" [m, ⟪pub "loc", pub "p"⟫] → RemoteAt es m) ∧ (∀ args, s ≠ node "check_rep" args)

theorem repOk_atom {es : List (Entry Fact Action)} {b : Bytes} (hb : b.view? AppF = none) :
    AllSub (RepOk es) b :=
  allSub_atom hb ⟨fun m h => (by rw [h, node_view] at hb; cases hb),
    fun args h => (by rw [h, node_view] at hb; cases hb)⟩

/-- **The attacker's rules keep `RepOk`**: it cannot apply `rep`, it applies `check_rep` only where
    it reduces, and an equation gives a subterm of an argument. -/
theorem repOk_app {es : List (Entry Fact Action)} {f : String} {args : List Bytes}
    (hc : sig.canApply f args = true) (h : ∀ a ∈ args, AllSub (RepOk es) a) :
    AllSub (RepOk es) (Tamarin.app sig f args) := by
  have hf := name_of_canApply hc
  rcases app_cases f args with ⟨hred, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]
    refine allSub_node (by rintro rfl; simp at hf) ⟨fun m hm => ?_, fun args' he' => ?_⟩ h
    · obtain ⟨rfl, -⟩ := node_inj hm; simp at hf
    · obtain ⟨rfl, -⟩ := node_inj he'
      have hd : sig.destructors.contains "check_rep" = true := by with_unfolding_all decide
      simp [Semantics.Signature.canApply, hred, hd] at hc
      exact hc.2 (by simpa using hd)
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2k hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (by simp)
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

/-- **The attacker's knowledge at every prefix of a trace with the restrictions has `RepOk`.** -/
theorem knows_repOk {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hrestr : Restrictions (build es)) :
    ∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) → AllSub (RepOk es) b := by
  refine knows_prefix_induction (fun pre hp ih b hk => ?_)
  have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) →
      AllSub (RepOk es) m := by
    intro u m hu hm
    obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
    exact ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk'
  refine Bytes.AttackerKnows.induction (AllSub (RepOk es)) b (build pre) (fun x hx => ?_)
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
      rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Init, p_0_, p_1_, p_0_1, plocp_0_11, inx_0_111, eventRemotexlocp_0_1111, p_0_111111,
        p_0_12, p_1_12, p_0_121, q_0_1211, inx_0_12111, eventRemotexlocq_0_121111, p_0_12111111,
        p_0_1212, p_1_1212, v_0_12121, inxr_0_121211, ifxcheckreprlocp_0_1212111, ifxcheckreprlocp_1_1212111,
        eventLocalxlocp_0_12121111, p_0_121211111, p_0_12121112] at ho; done)
      · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `loc ≠ <'loc', 'p'>`
        simp only [ReportRule, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
        have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
        have hxl := known_in (by omega) hin
        simp only [Tamarin.tuple, app_pair] at hxl
        have hloc : σ.loc ≠ ⟪pub "loc", pub "p"⟫ :=
          (hrestr.1 _ _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 σ.loc σ.loc)
            (by simp [ReportRule]))).1
        simp only [ReportRule, List.getElem_cons_zero, app_rep]
        refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => ?_⟩
          (fun a ha => ?_)
        · obtain ⟨-, hargs⟩ := node_inj hm
          simp only [List.cons.injEq, and_true] at hargs
          exact absurd hargs.2 hloc
        · exact absurd (node_inj he).1 (by decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hxl.arg (by simp)
          · exact hxl.arg (by simp)
      · -- the party `p` outputs `<x, rep(x, <'loc', 'p'>)>` after `Remote(x, <'loc', 'p'>)`
        simp only [outxrepxlocp_0_11111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by simp [outxrepxlocp_0_11111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, e1⟩ := origin_State_11111 hes h1
        have hrem : RemoteAt es σ.«x.1» :=
          ⟨_, act_of_step trace_disjoint hst1 (a := Action.Remote σ.«x.1» ⟪pub "loc", pub "p"⟫)
            (by simp [eventRemotexlocp_0_1111, e1])⟩
        obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
        obtain ⟨p2, σ2, hs2, hst2, rfl, e2⟩ := origin_State_1111 hes h2
        obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst2 rfl
        have hx : AllSub (RepOk es) σ.«x.1» := by
          have := known_in (by simp at hu1 hu2 hu3; omega) h3
          rwa [e2, e1] at this
        simp only [outxrepxlocp_0_11111, List.getElem_cons_zero]
        simp only [Tamarin.tuple, app_pair, app_rep]
        refine allSub_node (by decide) ⟨fun m hm => absurd (node_inj hm).1 (by decide),
          fun args he => absurd (node_inj he).1 (by decide)⟩ (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hx
        · refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
            (fun a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq] at hargs
            rw [← hargs.1]; exact hrem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hx
            · exact allSub_node (by decide) ⟨fun m hm => absurd (node_inj hm).1 (by decide),
                fun args he => absurd (node_inj he).1 (by decide)⟩ (fun a ha => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl <;> exact repOk_atom (bytes_disjoint.app_lit _))
      · -- the party `q` outputs `<x, rep(x, <'loc', 'q'>)>`
        simp only [outxrepxlocq_0_1211111, List.length_cons, List.length_nil] at ho
        obtain rfl : o = 0 := by omega
        have hpl : pre'.length < pre.length := by simp [outxrepxlocq_0_1211111] at hpos; omega
        obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
        obtain ⟨p1, σ1, hs1, hst1, rfl, e1⟩ := origin_State_1211111 hes h1
        obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
        obtain ⟨p2, σ2, hs2, hst2, rfl, e2⟩ := origin_State_121111 hes h2
        obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst2 rfl
        have hx : AllSub (RepOk es) σ.«x.2» := by
          have := known_in (by simp at hu1 hu2 hu3; omega) h3
          rwa [e2, e1] at this
        simp only [outxrepxlocq_0_1211111, List.getElem_cons_zero]
        simp only [Tamarin.tuple, app_pair, app_rep]
        refine allSub_node (by decide) ⟨fun m hm => absurd (node_inj hm).1 (by decide),
          fun args he => absurd (node_inj he).1 (by decide)⟩ (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hx
        · refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
            (fun a ha => ?_)
          · obtain ⟨-, hargs⟩ := node_inj hm
            simp only [List.cons.injEq, and_true, Tamarin.tuple, app_pair] at hargs
            obtain ⟨-, hargs⟩ := node_inj hargs.2
            simp only [List.cons.injEq, and_true] at hargs
            exact absurd (pub_inj hargs.2) (by decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hx
            · exact allSub_node (by decide) ⟨fun m hm => absurd (node_inj hm).1 (by decide),
                fun args he => absurd (node_inj he).1 (by decide)⟩ (fun a ha => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl <;> exact repOk_atom (bytes_disjoint.app_lit _))

/-! ## The lemma -/

/-- **`attested_comput`**: `Local(m, <'loc', 'p'>)` follows the check `m = check_rep(r, <'loc', 'p'>)`
    on a received `<m, r>`; the attacker knew it, so the check is not stuck: `r = rep(m, <'loc', 'p'>)`,
    whose `Remote(m, <'loc', 'p'>)` is logged. -/
theorem attested_comput_proof : attested_comput := by
  intro tr h _ hr i m hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, p_0_, p_1_, p_0_1, plocp_0_11, inx_0_111, eventRemotexlocp_0_1111,
    outxrepxlocp_0_11111, p_0_111111, p_0_12, p_1_12, p_0_121, q_0_1211, inx_0_12111, eventRemotexlocq_0_121111,
    outxrepxlocq_0_1211111, p_0_12111111, p_0_1212, p_1_1212, v_0_12121, inxr_0_121211, ifxcheckreprlocp_0_1212111,
    ifxcheckreprlocp_1_1212111, p_0_121211111, p_0_12121112] at hm; done)
  simp only [eventLocalxlocp_0_12121111, List.mem_singleton, Action.Local.injEq, and_true] at hm
  subst hm
  obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, hst1, rfl, er, ex⟩ := origin_State_12121111 hes h1
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst1
    (a := Action.Pred_Eq σ1.«x.3» (app sig "check_rep" [σ1.«r.1», ⟪pub "loc", pub "p"⟫]))
    (by simp [ifxcheckreprlocp_0_1212111]))
  obtain ⟨u2, -, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, er2, ex2⟩ := origin_State_1212111 hes h2
  obtain ⟨u3, -, h3, -⟩ := prem1_linear hst2 rfl
  obtain ⟨pre', hpfx, -, hk, -⟩ := in_origin hes h3
  have hok := knows_repOk hes hr pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  simp only [Tamarin.tuple, app_pair] at hok
  rw [er2, ex2] at hok
  have hx := hok.arg (a := σ1.«x.3») (by simp)
  have hrr := hok.arg (a := σ1.«r.1») (by simp)
  rw [← ex]
  rcases app_check_rep σ1.«r.1» ⟪pub "loc", pub "p"⟫ with ⟨-, hst'⟩ | ⟨m', hrep, he⟩
  · rw [hst'] at heq
    exact absurd heq (hx.self.2 _)
  · rw [he] at heq
    rw [heq]
    exact hrr.self.1 m' hrep
