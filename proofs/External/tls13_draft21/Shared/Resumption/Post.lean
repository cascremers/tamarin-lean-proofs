import External.tls13_draft21.Shared.Resumption.Resumption

namespace TLS13Draft21
open Tamarin.Semantics CausalPredecessor
abbrev payload (hs rms peer status m : M) := pair hs (pair rms (pair peer (pair status m)))
abbrev post (tid actor role hs rms peer status m : M) :=
  row "RPostHS" [cls tid, cls actor, cls role, cls (payload hs rms peer status m)]

/-- The state stores the transcript, peer and RMS in different columns.
The action packs them together with the handshake secret and status. -/
def route (last : String) (key : Bool) : ProjectedRoute TermProjection :=
  if key then
    ⟨[⟨"RRMS",false,[.arg 0,.arg 1,.arg 2,.arg 3]⟩],
      [⟨last ++ "_State_C4",false,[.arg 0,.arg 1,.pub "client",
        .app "pair" [.arg 2,.app "pair" [.arg 27,.arg 4]]]⟩,
       ⟨last ++ "_State_S4",false,[.arg 0,.arg 1,.pub "server",
        .app "pair" [.arg 2,.app "pair" [.arg 27,.arg 4]]]⟩],[]⟩
  else ⟨[sourceHS false], keyStages last false, []⟩

def packed (hs rms peer status m : TheoryTerm) : TheoryTerm :=
  .app "pair" [hs,.app "pair" [rms,.app "pair" [peer,.app "pair" [status,m]]]]

def postKey (key : Bool) (tid actor role hs rms peer m : TheoryTerm) :=
  if key then [tid, actor, role, .app "pair" [peer,.app "pair" [rms,m]]] else [tid,hs]

def readPost (last : String) (key : Bool) (r : Rule) (a : Fact TheoryTerm) :=
  let v := a.args[3]?.getD (.pub "")
  let hs := component v 0
  let tail := component v 1
  let rms := component tail 0
  let peer := component (component tail 1) 0
  let auth := component (component (component tail 1) 1) 0
  let m := component (component (component tail 1) 1) 1
  let arg := fun i => a.args[i]?.getD (.pub "")
  a.name != "RPostHS" ||
    (a.args == [arg 0,arg 1,arg 2,packed hs rms peer auth m] &&
     r.premises.any fun f => (route last key).carriers.any fun p =>
       TermProjection.raw p f == some (postKey key (arg 0) (arg 1) (arg 2) hs rms peer m))

def checks (last : String) (key : Bool) (r : Rule) :=
  ProjectedRoute.check TermProjection.raw (route last key) r && r.actions.all (readPost last key r)

variable {tid actor role hs rms peer status m : M} {rules : List Rule}
    {tr : Trace FV PV sig.equations} {time : Rat}

noncomputable def targetKey (key : Bool) (tid actor role hs rms peer m : M) :=
  if key then [cls tid, cls actor, cls role, cls (pair peer (pair rms m))] else [cls tid, cls hs]

private theorem readKey (key : Bool) {σ : GSubst FV PV}
    {x y z h k p a t : TheoryTerm}
    (eq : [x,y,z,packed h k p a t].map (fun v => cls (v.inst σ)) =
      (post tid actor role hs rms peer status m).args) :
    (postKey key x y z h k p t).map (fun v => cls (v.inst σ)) = targetKey key tid actor role hs rms peer m := by
  simp only [packed, Term.inst_app, List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨et, ea, er, rest⟩ := eq
  obtain ⟨eh, rest⟩ := pairParts rest
  obtain ⟨ek, rest⟩ := pairParts rest
  obtain ⟨ep, rest⟩ := pairParts rest
  have em := (pairParts rest).2
  cases key
  · simp only [postKey, targetKey, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, et, eh]
  · simp only [postKey, targetKey, ite_true, Term.inst_app, List.map_cons, List.map_nil, et, ea, er]
    exact congrArg (fun x => [cls tid, cls actor, cls role, x]) (pairClassCong ep (pairClassCong ek em))

theorem postPrior (valid : IsTrace sig rules tr)
    (last : String) (key : Bool)
    (checked : (rules ++ [freshRule]).all (checks last key) = true)
    (seen : tr.actionOccursAt (post tid actor role hs rms peer status m) time) :
    ∃ (u : Rat) (s : GFact FV PV sig.equations), tr.actionOccursAt s u ∧
      ProjectedRoute.Matches (TermProjection.ground sig.equations) (route last key).sources
        (targetKey key tid actor role hs rms peer m) s ∧ u < time := by
  let path := route last key
  let target := post tid actor role hs rms peer status m
  let k := targetKey key tid actor role hs rms peer m
  apply precedes _ (ProjectedRoute.Matches (TermProjection.ground _) path.carriers k)
    (· = target) valid _ seen rfl
  intro g hg
  constructor
  · obtain ⟨r, hr, σ, _, rfl⟩ := hg
    rintro ⟨f, hf, rfl'⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).2 a ha
    have name : a.name = "RPostHS" := congrArg Fact.name rfl'
    simp only [readPost, name, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      List.any_eq_true] at chk
    obtain ⟨form, b, hb, p, hp, raw⟩ := chk
    refine ⟨b.inst _ σ, List.mem_map_of_mem hb, p, hp, ?_⟩
    rw [TermProjection.natural,raw,Option.map_some]
    apply congrArg some
    apply readKey (status := status) (σ := σ)
    rw [← form]
    exact congrArg Fact.args rfl'
  · apply ProjectedRoute.propagates TermProjection.raw (TermProjection.ground _) (TermProjection.natural _)
      path (rules := rules) _ _ _ hg
    exact List.all_eq_true.mpr (fun r hr => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).1)

/-- Reuse the signature proof. Each application checks definitional equality
with the supplied model's signature and keeps all its rules. -/
abbrev model (T : Theory) := { T with sig := sig }

def typed (T : Theory) (label : String) : Bool :=
  ((model T).actionPatterns label).all (fun a =>
    !a.persistent && a.args.length == 4 && a.args.all (Term.declared sig))

def one (T : Theory) (label : String) : Bool :=
  ((model T).protocolAndDeductionRules ++ [freshRule]).all
    (fun r => (r.actions.filter (·.name == label)).length ≤ 1)

def pathStates (key : Bool) : IndexedBudget.Fields :=
  ["F_State_C1","F_State_C2a","F_State_S0","F_State_S1","F_State_S2a"].map (·,0) ++
  (if key then ["F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
    "F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3"].map (·,0) else [])

def label (key : Bool) := if key then "RRMS" else "RHS"

structure PostCheck (T : Theory) (last : String) (key : Bool) : Prop where
  routeOK : ((model T).protocolAndDeductionRules ++ [freshRule]).all (checks last key) = true
  types : typed T (label key) = true
  single : one T (label key) = true
  clean : (model T).protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  balanced : ((model T).protocolAndDeductionRules ++ [freshRule]).all
    (IndexedBudget.balanced (pathStates key) [(label key,0)]) = true

variable {T : Theory} {last : String} {key : Bool}

theorem priorRow (valid : IsTrace sig (model T).protocolAndDeductionRules tr)
    (check : PostCheck T last key)
    (seen : tr.actionOccursAt (post tid actor role hs rms peer status m) time) :
    ∃ (u : Rat) (b c : Q), tr.actionOccursAt (row (label key)
      [cls tid, b, c, if key then cls (pair peer (pair rms m)) else cls hs]) u ∧
        u < time ∧ (key = true → b = cls actor ∧ c = cls role) := by
  obtain ⟨u, s, event, ⟨p,hp,fields⟩, earlier⟩ := postPrior valid _ _ check.routeOK seen
  have name : s.name = p.name := by
    unfold TermProjection.ground TermProjection.key at fields
    split at fields
    · exact ‹_ ∧ _›.1
    · contradiction
  have named : s.name = label key := by
    rw [name]
    cases key <;> obtain rfl := List.mem_singleton.mp hp <;> rfl
  obtain ⟨xs, _, rfl⟩ := (model T).action_arguments (label key) 4 ok.natsyms check.types valid event named
  change tr.actionOccursAt (row (label key) [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3)]) u at event
  refine ⟨u, cls (xs 1), cls (xs 2), ?_, earlier, ?_⟩
  · cases key
    · obtain rfl := List.mem_singleton.mp hp
      change some [cls (xs 0),cls (xs 3)] = some [cls tid, cls hs] at fields
      simp only [Option.some.injEq,List.cons.injEq,and_true] at fields
      rw [fields.1, fields.2] at event
      exact event
    · obtain rfl := List.mem_singleton.mp hp
      change some [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3)] =
        some [cls tid,cls actor,cls role,cls (pair peer (pair rms m))] at fields
      simp only [Option.some.injEq,List.cons.injEq,and_true] at fields
      rw [fields.1, fields.2.2.2] at event
      exact event
  · rintro rfl
    obtain rfl := List.mem_singleton.mp hp
    change some [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3)] =
      some [cls tid,cls actor,cls role,cls (pair peer (pair rms m))] at fields
    simp only [Option.some.injEq,List.cons.injEq,and_true] at fields
    exact ⟨fields.2.1,fields.2.2.1⟩

theorem postStable (valid : IsTrace sig (model T).protocolAndDeductionRules tr)
    (check : PostCheck T last key) {hs' rms' peer' status' m' : M} {time' : Rat}
    (seen : tr.actionOccursAt (post tid actor role hs rms peer status m) time)
    (seen' : tr.actionOccursAt (post tid actor role hs' rms' peer' status' m') time') :
    (if key then cls (pair peer (pair rms m)) else cls hs) =
      (if key then cls (pair peer' (pair rms' m')) else cls hs') := by
  obtain ⟨u,b,c,a,_,_⟩ := priorRow valid check seen
  obtain ⟨v,d,e,a',_,_⟩ := priorRow valid check seen'
  have eq := IndexedBudget.uniqueTime (T := model T)
    _ _ check.balanced check.clean valid (cls tid) (by simp [IndexedBudget.field])
    (by simp [IndexedBudget.field]) a a'
  subst v
  have same := Theory.sameTimeAction (T := model T) valid _ check.single rfl rfl a a'
  exact Option.some.inj (congrArg (fun f => f.args[3]?) same)

end TLS13Draft21
