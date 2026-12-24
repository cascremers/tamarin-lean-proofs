/-
  Design document §14 items 31 and 34, D148: `attested_comput` of
  `examples/sapic/export/ExistingSapicModels/AC.spthy` (attested computation with `locations-report`,
  `dest-pairing` and the store), on Tamarin's translation of the processes, without hypotheses.

  The theory is `feature-locations/AC.spthy` with `dest-pairing`; the proof is that of
  `Distribution/examples/sapic/fast/feature_locations/AC/Proofs.lean`. As in `SapicXReportConditionProofs.lean`: every report `rep(m, 'loc')` that the attacker knows has
  its `Remote(m, 'loc')`, and no `check_rep(…)` is stuck (`RepOk`, for every subterm). The remote
  server's output `<o, rep(<o, i, lio>, 'loc')>` contains the input `i` and the value `lio` that it
  looked up in the store, so the invariant also covers the store: every value inserted
  (`L_PureState(s, v)`) has `RepOk`, as it is `'init'` or built from received values and values
  looked up before. The attacker's knowledge and the store are proven together, by strong induction
  on the position in the trace (`knows_store_induction`).
-/
import Distribution.examples.sapic.export.ExistingSapicModels.AC.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicXKit

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR Tamarin.SapicX
open Tamarin.Notation

namespace AttestedComputation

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
    f ∈ ["check_rep", "fst", "get_rep", "list", "pair", "prog", "report", "snd"] := by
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

/-- `Remote(m, 'loc')` is logged. -/
def RemoteAt (es : List (Entry Fact Action)) (m : Bytes) : Prop :=
  ∃ j, ActionAt (build es) j (LAction.user (Action.Remote m (pub "loc")))

/-- A report `rep(m, 'loc')` has its `Remote(m, 'loc')`, and no destructor `check_rep` is stuck. -/
def RepOk (es : List (Entry Fact Action)) (s : Bytes) : Prop :=
  (∀ m, s = node "rep" [m, pub "loc"] → RemoteAt es m) ∧ (∀ args, s ≠ node "check_rep" args)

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

/-- A node of a public constructor without equations (`pair`, `prog`, `list`). -/
theorem allSub_plain {es : List (Entry Fact Action)} {f : String} {args : List Bytes}
    (hf : f = "pair" ∨ f = "prog" ∨ f = "list") (h : ∀ a ∈ args, AllSub (RepOk es) a) :
    AllSub (RepOk es) (node f args) :=
  allSub_node (by rcases hf with rfl | rfl | rfl <;> decide)
    ⟨fun m hm => by rcases hf with rfl | rfl | rfl <;> exact absurd (node_inj hm).1 (by decide),
     fun args' he => by rcases hf with rfl | rfl | rfl <;> exact absurd (node_inj he).1 (by decide)⟩ h

theorem app_prog (xs : List Bytes) : Tamarin.app sig "prog" xs = node "prog" xs := by
  rcases app_cases "prog" xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; simp at this

theorem app_list (xs : List Bytes) : Tamarin.app sig "list" xs = node "list" xs := by
  rcases app_cases "list" xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · rcases mem_sig_rules hq with rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; simp at this

/-- A fresh value. -/
theorem fresh_atom (t : Nat) : (freshVec t 1)[0].view? AppF = none := by
  rw [freshVec_get _ _ 0 (by decide)]; exact bytes_disjoint.app_rnd _ _

section Chains

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The remote server after `new r`: it received `i` and looked up `lio` before, and `r` is fresh. -/
theorem r_ctx {u : Nat} {sc lk i lio r st : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_111111111111 sc lk i lio r st)))) :
    (∃ u1, u1 < u ∧ es[u1]? = some (.st (.In i))) ∧
    (∃ u2, u2 < u ∧ es[u2]? = some (.st (.user (Fact.L_PureState st lio)))) ∧ r.view? AppF = none := by
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, e1, e2, e3, e4⟩ := origin_State_111111111111 hes h
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, f2, f3, f4⟩ := origin_State_11111111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst2 rfl
  obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst2 rfl
  obtain ⟨p4, σ4, hs4, hst4, rfl, -, -, g3, g4⟩ := origin_State_1111111111 hes h4
  obtain ⟨u5, hu5, h5, -⟩ := prem0_linear hst4 rfl
  obtain ⟨p5, σ5, hs5, hst5, rfl, -, -, k3, k4⟩ := origin_State_111111111 hes h5
  obtain ⟨u6, hu6, h6, -⟩ := prem1_linear hst5 rfl
  refine ⟨⟨u3, by simp at *; omega, by rw [← e1, ← f2]; exact h3⟩,
    ⟨u6, by simp at *; omega, by rw [← e4, ← f4, ← g4, ← k4, ← e2, ← f3, ← g3, ← k3]; exact h6⟩, ?_⟩
  rw [← e3]; exact fresh_atom _

/-- The verifier after its lookup and `event Read`: it received `<i, o, r>` and looked up `lio`. -/
theorem v_ctx {u : Nat} {sc lk st i lio o r : Bytes}
    (h : es[u]? = some (.st (.user (Fact.State_121111111111 sc lk st i lio o r)))) :
    (∃ u1, u1 < u ∧ es[u1]? = some (.st (.In ⟪i, o, r⟫))) ∧
    (∃ u2, u2 < u ∧ es[u2]? = some (.st (.user (Fact.L_PureState st lio)))) := by
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, e2, e3, e4, e5, e6⟩ := origin_State_121111111111 hes h
  obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, f2, f3, f4, f5, f6⟩ := origin_State_12111111111 hes h2
  obtain ⟨u3, hu3, h3, -⟩ := prem1_linear hst2 rfl
  obtain ⟨u4, hu4, h4, -⟩ := prem0_linear hst2 rfl
  obtain ⟨p4, σ4, hs4, hst4, rfl, -, g2, g3, g4, g5⟩ := origin_State_1211111111 hes h4
  obtain ⟨u5, hu5, h5, -⟩ := prem0_linear hst4 rfl
  obtain ⟨p5, σ5, hs5, hst5, rfl, -, k2, k3, k4, k5⟩ := origin_State_121111111 hes h5
  obtain ⟨u6, hu6, h6, -⟩ := prem1_linear hst5 rfl
  refine ⟨⟨u6, by simp at *; omega, ?_⟩, ⟨u3, by simp at *; omega, ?_⟩⟩
  · rw [← e3, ← f3, ← g3, ← k3, ← e5, ← f5, ← g4, ← k4, ← e6, ← f6, ← g5, ← k5]; exact h6
  · rw [← e2, ← f2, ← e4, ← f4]; exact h3

end Chains

/-- The store's invariant at position `u`: an inserted value has `RepOk`. -/
def StoreOk (es : List (Entry Fact Action)) (u : Nat) : Prop :=
  ∀ s v, es[u]? = some (.st (.user (Fact.L_PureState s v))) → AllSub (RepOk es) v

/-- **The attacker's knowledge at every prefix, and the store, have `RepOk`.** -/
theorem knows_repOk {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hrestr : Restrictions (build es)) :
    (∀ pre : List (Entry Fact Action), pre <+: es → ∀ b, b.AttackerKnows (build pre) → AllSub (RepOk es) b) ∧
    ∀ u, StoreOk es u := by
  refine knows_store_induction (fun pre hp hS ih b hk => ?_) (fun u hS ih => ?_)
  · have known_in : ∀ {u : Nat} {m : Bytes}, u < pre.length → es[u]? = some (.st (.In m)) →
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
        rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (simp [Init, p_0_, p_1_, p_0_1, newstate_0_11, newStateChannelchannel_0_111, insertstateinit_0_1111, p_0_11111, p_1_11111, r_0_111111, lockstate_0_1111111, lookupstateaslio_0_11111111, eventReadlio_0_111111111, ini_0_1111111111, newr_0_11111111111, eventRemoteprogrilioilioloc_0_111111111111, insertstatelistprogriliolistilio_0_11111111111111, unlockstate_0_111111111111111, p_0_1111111111111111, p_0_12, p_1_12, newstate_0_121, newStateChannelchannel_0_1211, insertstateinit_0_12111, p_0_121111, p_1_121111, v_0_1211111, inior_0_12111111, lockstate_0_121111111, lookupstateaslio_0_1211111111, eventReadlio_0_12111111111, ifoiliocheckreprloc_0_121111111111, ifoiliocheckreprloc_1_121111111111, eventLocaloilioloc_0_1211111111111, insertstatelistolistilio_0_12111111111111, unlockstate_0_121111111111111, p_0_1211111111111111, insertstatelio_0_1211111111112, unlockstate_0_12111111111121, p_0_121111111111211] at ho; done)
        · -- `ReportRule` outputs `rep(x, loc)` for a received `<x, loc>`, with `loc ≠ 'loc'`
          simp only [ReportRule, List.length_cons, List.length_nil] at ho
          obtain rfl : o = 0 := by omega
          obtain ⟨u, hu, hin, -⟩ := prem0_linear hst rfl
          have hpl : pre'.length < pre.length := by simp [ReportRule] at hpos; omega
          have hxl := known_in (by omega) hin
          simp only [Tamarin.tuple, app_pair] at hxl
          have hloc : σ.loc ≠ pub "loc" :=
            hrestr.1 _ _ (act_of_step trace_disjoint hst (a := Action.Restr_ReportRule_1 σ.loc) (by simp [ReportRule]))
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
        · -- the server outputs `<o, rep(<o, i, lio>, 'loc')>` after `Remote(<o, i, lio>, 'loc')`
          simp only [outprogriliorepprogrilioilioloc_0_1111111111111, List.length_cons, List.length_nil] at ho
          obtain rfl : o = 0 := by omega
          have hpl : pre'.length < pre.length := by
            simp [outprogriliorepprogrilioilioloc_0_1111111111111] at hpos; omega
          obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
          obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, e1, e2, e3, -⟩ := origin_State_1111111111111 hes h1
          have hrem : RemoteAt es ⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), σ.«i.1», σ.«lio.1»⟫ :=
            ⟨_, act_of_step trace_disjoint hst1
              (a := Action.Remote ⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), σ.«i.1», σ.«lio.1»⟫ (pub "loc"))
              (by simp [eventRemoteprogrilioilioloc_0_111111111111, e1, e2, e3])⟩
          obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
          obtain ⟨⟨ui, hui, hi⟩, ⟨ul, hul, hl⟩, hr⟩ := r_ctx hes h2
          have hx : AllSub (RepOk es) σ.«i.1» := by
            rw [← e1]; exact known_in (by simp at hu1 hu2; omega) hi
          have hlio : AllSub (RepOk es) σ.«lio.1» := by
            rw [← e2]; exact hS _ (by simp at hu1 hu2; omega) _ _ hl
          have hrr : AllSub (RepOk es) σ.«r.1» := by rw [← e3]; exact repOk_atom hr
          have hprog : AllSub (RepOk es) prog(σ.«r.1», σ.«i.1», σ.«lio.1») := by
            rw [app_prog]; refine allSub_plain (by simp) (fun a ha => ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> assumption
          have htup : AllSub (RepOk es) ⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), σ.«i.1», σ.«lio.1»⟫ := by
            simp only [Tamarin.tuple, app_pair]
            refine allSub_plain (by simp) (fun a ha => ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hprog
            · refine allSub_plain (by simp) (fun a ha => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> assumption
          simp only [outprogriliorepprogrilioilioloc_0_1111111111111, List.getElem_cons_zero]
          have e : ⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), rep(⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), σ.«i.1», σ.«lio.1»⟫, pub "loc")⟫
              = node "pair" [prog(σ.«r.1», σ.«i.1», σ.«lio.1»),
                  rep(⟪prog(σ.«r.1», σ.«i.1», σ.«lio.1»), σ.«i.1», σ.«lio.1»⟫, pub "loc")] := by
            simp only [Tamarin.tuple]; exact app_pair _
          rw [e]
          refine allSub_plain (by simp) (fun a ha => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hprog
          · rw [app_rep]
            refine allSub_node (by decide) ⟨fun m hm => ?_, fun args he => absurd (node_inj he).1 (by decide)⟩
              (fun a ha => ?_)
            · obtain ⟨-, hargs⟩ := node_inj hm
              simp only [List.cons.injEq] at hargs
              rw [← hargs.1]; exact hrem
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact htup
              · exact repOk_atom (bytes_disjoint.app_lit _)
  · -- the store: `'init'`, or values built from received and looked-up values
    have known_in : ∀ {w : Nat} {m : Bytes}, w < u → es[w]? = some (.st (.In m)) → AllSub (RepOk es) m := by
      intro w m hw hm
      obtain ⟨pre', hpfx, rfl, hk', -⟩ := in_origin hes hm
      exact ih pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) (by omega) _ hk'
    intro s v hv
    rcases origin_L_PureState hes hv with ⟨p, σ, hs, hst, rfl, -, rfl⟩ | ⟨p, σ, hs, hst, rfl, -, rfl⟩ |
      ⟨p, σ, hs, hst, rfl, -, rfl⟩ | ⟨p, σ, hs, hst, rfl, -, rfl⟩ | ⟨p, σ, hs, hst, rfl, -, rfl⟩
    · exact repOk_atom (bytes_disjoint.app_lit _)
    · -- the server inserts `list(prog(r, i, lio), list(i, lio))`
      obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
      obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, e1, e2, e3, -⟩ := origin_State_11111111111111 hes h1
      obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
      obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, f1, f2, f3, -⟩ := origin_State_1111111111111 hes h2
      obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
      obtain ⟨⟨ui, hui, hi⟩, ⟨ul, hul, hl⟩, hr⟩ := r_ctx hes h3
      have hx : AllSub (RepOk es) σ.«i.1» := by
        rw [← e1, ← f1]; exact known_in (by simp at *; omega) hi
      have hlio : AllSub (RepOk es) σ.«lio.1» := by
        rw [← e2, ← f2]; exact hS _ (by simp at *; omega) _ _ hl
      have hrr : AllSub (RepOk es) σ.«r.1» := by rw [← e3, ← f3]; exact repOk_atom hr
      rw [app_list, app_prog, app_list]
      refine allSub_plain (by simp) (fun a ha => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · refine allSub_plain (by simp) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · refine allSub_plain (by simp) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> assumption
    · exact repOk_atom (bytes_disjoint.app_lit _)
    · -- the verifier inserts `list(o, list(i, lio))`
      obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
      obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, -, e1, e2, e3, -⟩ := origin_State_12111111111111 hes h1
      obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
      obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, -, f1, f2, f3, -⟩ := origin_State_1211111111111 hes h2
      obtain ⟨u3, hu3, h3, -⟩ := prem0_linear hst2 rfl
      obtain ⟨⟨ui, hui, hi⟩, ⟨ul, hul, hl⟩⟩ := v_ctx hes h3
      have hin := known_in (by simp at *; omega) hi
      simp only [Tamarin.tuple, app_pair] at hin
      have hx : AllSub (RepOk es) σ.«i.2» := by rw [← e1, ← f1]; exact hin.arg (by simp)
      have ho : AllSub (RepOk es) σ.«o.2» := by
        rw [← e3, ← f3]; exact (hin.arg (a := node "pair" [σ2.«o.2», σ2.«r.2»]) (by simp)).arg (by simp)
      have hlio : AllSub (RepOk es) σ.«lio.2» := by
        rw [← e2, ← f2]; exact hS _ (by simp at *; omega) _ _ hl
      rw [app_list, app_list]
      refine allSub_plain (by simp) (fun a ha => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ho
      · refine allSub_plain (by simp) (fun a ha => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> assumption
    · -- the verifier inserts `lio` again
      obtain ⟨u1, hu1, h1, -⟩ := prem0_linear hst rfl
      obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, -, -, e2, -, -⟩ := origin_State_1211111111112 hes h1
      obtain ⟨u2, hu2, h2, -⟩ := prem0_linear hst1 rfl
      obtain ⟨⟨ui, hui, hi⟩, ⟨ul, hul, hl⟩⟩ := v_ctx hes h2
      rw [← e2]; exact hS _ (by simp at *; omega) _ _ hl

/-! ## The lemma -/

/-- **`attested_comput`**: `Local(<o, i, lio>, 'loc')` follows the check `<o, i, lio> = check_rep(r, 'loc')`
    on a received `<i, o, r>`; the attacker knew it, so the check is not stuck: `r = rep(<o, i, lio>, 'loc')`,
    whose `Remote(<o, i, lio>, 'loc')` is logged. -/
theorem attested_comput_proof : attested_comput := by
  intro tr h _ hr i m hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, p_0_, p_1_, p_0_1, newstate_0_11, newStateChannelchannel_0_111, insertstateinit_0_1111, p_0_11111, p_1_11111, r_0_111111, lockstate_0_1111111, lookupstateaslio_0_11111111, eventReadlio_0_111111111, ini_0_1111111111, newr_0_11111111111, eventRemoteprogrilioilioloc_0_111111111111, outprogriliorepprogrilioilioloc_0_1111111111111, insertstatelistprogriliolistilio_0_11111111111111, unlockstate_0_111111111111111, p_0_1111111111111111, p_0_12, p_1_12, newstate_0_121, newStateChannelchannel_0_1211, insertstateinit_0_12111, p_0_121111, p_1_121111, v_0_1211111, inior_0_12111111, lockstate_0_121111111, lookupstateaslio_0_1211111111, eventReadlio_0_12111111111, ifoiliocheckreprloc_0_121111111111, ifoiliocheckreprloc_1_121111111111, insertstatelistolistilio_0_12111111111111, unlockstate_0_121111111111111, p_0_1211111111111111, insertstatelio_0_1211111111112, unlockstate_0_12111111111121, p_0_121111111111211] at hm; done)
  simp only [eventLocaloilioloc_0_1211111111111, List.mem_singleton, Action.Local.injEq, and_true] at hm
  subst hm
  obtain ⟨u1, -, h1, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, hst1, rfl, -, -, -, ei, el, eo, er⟩ := origin_State_1211111111111 hes h1
  have heq := hr.2.1 _ _ _ (act_of_step trace_disjoint hst1
    (a := Action.Pred_Eq ⟪σ1.«o.2», σ1.«i.2», σ1.«lio.2»⟫ (app sig "check_rep" [σ1.«r.2», pub "loc"]))
    (by simp [ifoiliocheckreprloc_0_121111111111]))
  obtain ⟨u2, -, h2, -⟩ := prem0_linear hst1 rfl
  obtain ⟨⟨ui, -, hi'⟩, -⟩ := v_ctx hes h2
  obtain ⟨pre', hpfx, -, hk, -⟩ := in_origin hes hi'
  have hok := (knows_repOk hes hr).1 pre' (List.IsPrefix.trans (List.prefix_append _ _) hpfx) _ hk
  simp only [Tamarin.tuple, app_pair] at hok
  have hrr := (hok.arg (a := node "pair" [σ1.«o.2», σ1.«r.2»]) (by simp)).arg (a := σ1.«r.2») (by simp)
  rw [← ei, ← el, ← eo]
  rcases app_check_rep σ1.«r.2» (pub "loc") with ⟨-, hst'⟩ | ⟨m', hrep, he⟩
  · rw [hst'] at heq
    simp only [Tamarin.tuple, app_pair] at heq
    exact absurd (node_inj heq).1 (by decide)
  · rw [he] at heq
    rw [heq]
    exact hrr.self.1 m' hrep
