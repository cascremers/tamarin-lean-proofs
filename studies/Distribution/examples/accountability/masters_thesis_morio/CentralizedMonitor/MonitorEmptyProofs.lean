import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel
import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.MonitorLog
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace CentralizedMonitor
open Tamarin.Semantics CausalPredecessor MonitorLog
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace MonitorRoles

abbrev E := deep.sig.equations
abbrev role (x : M) (r : String) : M :=
  .app "pair" [.pub "roles".toUTF8, .app "pair" [x, .pub r.toUTF8]]
def field (k : Nat) (r : String) : KeyExpr :=
  .app "pair" [.pub "roles", .app "pair" [.arg k, .pub r]]
def route (carriers : List TermProjection) : ProjectedRoute TermProjection :=
  ⟨[⟨"IsIn", false, [.arg 0]⟩], carriers, []⟩

abbrev rD : List TermProjection :=
  [⟨"State_1112112111111", false, [field 5 "D"]⟩,
   ⟨"State_111211211111", false, [field 4 "D"]⟩]
abbrev rC : List TermProjection :=
  [⟨"State_1112112111111", false, [field 2 "C"]⟩,
   ⟨"State_111211211111", false, [field 2 "C"]⟩,
   ⟨"State_11121121111", false, [field 2 "C"]⟩]

variable {tr : Trace FV PV E} (adm : deep.IsAdmissibleTrace tr)
  (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
include adm θ sorts

-- Both successful lookups require an actual role assignment.
theorem inserted {i : Rat} {σ : GSubst FV PV}
    (fire : RuleOccurrence deep tr i deep.rules[61] σ)
    (key : M) (built : key.Built deep.sig) (ps : List TermProjection)
    (checked : (deep.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.check TermProjection.raw (route ps)) = true)
    (marked : Has (ProjectedRoute.Matches (TermProjection.ground E) ps [Q key])
       (deep.rules[61].inst E σ).premises) :
    ∃ t, tr.actionOccursAt ⟨"Insert", false, [Q key, Q (.app "true" [])]⟩ t := by
  obtain ⟨j, f, seen, ⟨p, mem, hit⟩, _⟩ :=
    fire.before _ _ (ProjectedRoute.propagates TermProjection.raw (TermProjection.ground E)
      (TermProjection.natural E) (route ps) checked [Q key]) marked
  obtain rfl := List.mem_singleton.mp mem
  have name : f.name = "IsIn" := by
    unfold TermProjection.ground TermProjection.key at hit
    split at hit
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs, typed, rfl⟩ := deep.action_arguments "IsIn" 2
    (by intro h; contradiction) (by decide +kernel) adm.1 seen name
  change some [Q (xs 0)] = some [Q key] at hit
  change tr.actionOccursAt ⟨"IsIn", false, [Q (xs 0), Q (xs 1)]⟩ j at seen
  rw [(List.cons.inj (Option.some.inj hit)).1] at seen
  obtain ⟨t, ⟨insert, _⟩, _⟩ := adm.2 deep.restrictions[7] (List.getElem_mem ..)
    θ sorts key built (xs 1) (typed 1) j seen
  change tr.actionOccursAt ⟨"Insert", false, [Q key, Q (xs 1)]⟩ t at insert
  have same := action_expression (T := deep) adm.1 "Insert" (.arg 1) (.app "true" [])
    (by decide +kernel) insert rfl
  change Q (xs 1) = Q (.app "true" []) at same
  rw [same] at insert
  exact ⟨t,insert⟩

omit adm θ sorts in
theorem builtRole (p : PV) (r : String) : (role (.pub p) r).Built deep.sig := by
  refine .app _ _ (by rfl) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact .pub _
  refine .app _ _ (by rfl) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;> exact .pub _

def distinguish : EquationModel FV PV Shape where
  fresh _ := .atom
  pub p := if p = "D".toUTF8 then .atom else .pair .atom .atom
  app := shape.app

omit adm θ sorts in
theorem different : ¬ EqE E (.pub "D".toUTF8 : M) (.pub "C".toUTF8) := by
  have sound : distinguish.Respects E := by
    intro e mem σ
    repeat first
      | obtain rfl | mem := List.mem_cons.mp mem
      | exact (List.not_mem_nil mem).elim
      | rfl
  intro eq
  have impossible := distinguish.sound sound eq
  change Shape.atom = Shape.pair _ _ at impossible
  contradiction

theorem separate {i : Rat} {σ : GSubst FV PV}
    (fire : RuleOccurrence deep tr i deep.rules[61] σ)
    (u v : PV) (hu : σ ⟨"x.3",.pub⟩ = .pub u) (hv : σ ⟨"y.2",.pub⟩ = .pub v) :
    ¬ EqE E (.pub u : M) (.pub v) := by
  obtain ⟨t, ht⟩ := inserted adm θ sorts fire _ (builtRole u "D") rD
    (by decide +kernel)
    (by
      refine ⟨_, .head _, _, .head _, ?_⟩
      rw [TermProjection.natural]
      change some [Q (role (σ ⟨"x.3",.pub⟩) "D")] = _
      rw [hu])
  obtain ⟨s, hs⟩ := inserted adm θ sorts fire _ (builtRole v "C") rC
    (by decide +kernel)
    (by
      refine ⟨_, .head _, _, .head _, ?_⟩
      rw [TermProjection.natural]
      change some [Q (role (σ ⟨"y.2",.pub⟩) "C")] = _
      rw [hv])
  intro eq
  have keys : Q (role (.pub u) "C") = Q (role (.pub v) "C") :=
    Msg.cls_eq_iff.mpr (EqE.cong "pair" [.pub "roles".toUTF8] []
      (EqE.cong "pair" [] [.pub "C".toUTF8] eq))
  rw [← keys] at hs
  exact different (adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorts
    (.pub u) (.pub _) (.pub "D".toUTF8) (.pub _) (.pub "C".toUTF8) (.pub _) t s ⟨ht,hs⟩).2

theorem logged {a id : M} {j : Rat}
    (event : tr.actionOccursAt ⟨"Execute", false, [Q a,Q id]⟩ j) :
    ∃ (i : Rat) (u : PV),
      tr.actionOccursAt ⟨"Log", false, [Q (.pub u),Q a,Q id]⟩ i ∨
      ∃ v : PV, tr.actionOccursAt ⟨"Log", false, [Q (.app "pair" [.pub u,.pub v]),Q a,Q id]⟩ i ∧
        ¬ EqE E (.pub u : M) (.pub v) := by
  obtain ⟨i, xs, _, ⟨seen,hit⟩, _⟩ :=
    priorArguments deep ⟨"Log", false, some [1,2]⟩ ⟨"Execute", false, some [0,1]⟩
      [⟨"State_111211111111", false, some [5,0]⟩,
       ⟨"State_11121121111111", false, some [7,3]⟩] 3
      (by decide +kernel) (by decide +kernel) (by intro h; contradiction)
      adm.1 event (k := [Q a, Q id]) rfl
  change some [Q (xs 1),Q (xs 2)] = some [Q a, Q id] at hit
  change tr.actionOccursAt ⟨"Log", false, [Q (xs 0),Q (xs 1),Q (xs 2)]⟩ i at seen
  have eq := List.cons.inj (Option.some.inj hit)
  rw [eq.1, (List.cons.inj eq.2).1] at seen
  obtain ⟨ep, mem, σ, fire, act⟩ := Theory.emitter_of_occurs adm.1 seen
  change ep ∈ [(deep.rules[46], deep.rules[46].actions[0]),
    (deep.rules[61], deep.rules[61].actions[0])] at mem
  obtain ⟨u, hu⟩ := fire.sorted ⟨"x.3",.pub⟩
  obtain ⟨v, hv⟩ := fire.sorted ⟨"y.2",.pub⟩
  refine ⟨i,u,?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have eq : Q (σ ⟨"x.3",.pub⟩) = Q (xs 0) := (List.cons.inj (congrArg Fact.args act)).1
    rw [hu] at eq
    rw [← eq] at seen
    exact .inl seen
  · have eq : Q (.app "pair" [σ ⟨"x.3",.pub⟩,σ ⟨"y.2",.pub⟩]) = Q (xs 0) :=
      (List.cons.inj (congrArg Fact.args act)).1
    rw [hu,hv] at eq
    rw [← eq] at seen
    exact .inr ⟨v,seen,separate adm θ sorts fire u v hu hv⟩

end MonitorRoles

theorem acc_verif_empty_proof : acc_verif_empty := by
  intro tr adm θ ht empty a ha id hid j ex
  apply Classical.byContradiction
  intro invalid
  obtain ⟨i,u,h | ⟨v,h,diff⟩⟩ := MonitorRoles.logged adm θ ht (a := a) (id := id) (j := j) ex
  · exact empty (.inl ⟨.pub u,.pub _,a,ha,id,hid,i,j,⟨⟨h,ex⟩,invalid⟩,notPair rfl⟩)
  · apply empty
    refine .inr ⟨.pub u,.pub _,.pub v,.pub _,a,ha,id,hid,i,j,⟨⟨⟨h,ex⟩,diff⟩,invalid⟩,?_⟩
    rintro ⟨z,hz,b,hb,n,hn,s,t,⟨bad,_⟩,same⟩
    apply empty
    refine .inl ⟨z,hz,b,hb,n,hn,s,t,bad,notPair ?_⟩
    rcases same with eq | eq <;> exact shape.sound ok eq

end CentralizedMonitor
