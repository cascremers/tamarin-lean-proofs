import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsStatus

namespace OCSPS.Accountability
open Tamarin.Semantics ConstructorOccurrence CausalPredecessor
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem pairCong {x y a b : M} (h : Q x = Q a) (k : Q y = Q b) : Q (pair x y) = Q (pair a b) := by
  change Msg.cls E (.app "pair" [x,y]) = Msg.cls E (.app "pair" [a,b])
  rw [Msg.cls_app,Msg.cls_app]; simp only [List.map_cons,List.map_nil,h,k]

theorem skInjective {x y : M} (h : Q (sk x) = Q (sk y)) : Q x = Q y :=
  ((owner x).symm.trans (unary "id" (unary "pk" h))).trans (owner y)

theorem serverNotResponder {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 61) σ)
    (registered : Registered ex (Q (P σ "x.2"))) : False := by
  obtain ⟨x,built,same,t,ins⟩ := registered
  obtain ⟨j,τ,_,reg,eq⟩ := LocalStateHistory.earlier 48 61 [pv "x.2"] ctx.valid fire (.head _) (by decide +kernel)
  have e : Q (P τ "x.2") = Q x := (eq _ (.head _)).trans same.symm
  have registrationKey : Q (role (P τ "x.2") (lit "S")) = Q (role x (lit "S")) := pairCong rfl (pairCong e rfl)
  have serv := (reg.firingAt ctx.valid).action (act0 48) (.head _)
  change Seen ex "Insert" [Q (role (P τ "x.2") (lit "S")),Q truth] (tick j) at serv
  rw [registrationKey] at serv
  have impossible := (ctx.adm.2 deep.restrictions[1] (List.getElem_mem ..) ctx.θ ctx.sorted x built
    (lit "R") (.pub _) (lit "S") (.pub _) t (tick j) ⟨ins,serv⟩).2
  exact different (Msg.cls_eq_iff.mpr impossible) (some (.inl "R".toUTF8)) (some (.inl "S".toUTF8)) rfl rfl (by decide)

theorem leaking {ex i σ} (n : Nat) (member : n ∈ [71,72,101,102]) (ctx : Context ex) (fire : Fire ex i (ruleAt n) σ) :
    Corrupted ex (Q (P σ (if n < 100 then "x.2" else "x.3"))) := by
  let start := if n < 100 then 67 else 100
  let actor := pv (if n < 100 then "x.2" else "x.3")
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain ⟨j,τ,_,bad,eq⟩ := LocalStateHistory.earlier start n [actor] ctx.valid fire
    (by rcases member with rfl|rfl|rfl|rfl <;> exact .head _)
    (by rcases member with rfl|rfl|rfl|rfl <;> decide +kernel)
  have same : Q (τ actor) = Q (σ actor) := eq actor (.head _)
  change Corrupted ex (Q (σ actor))
  rw [← same]
  exact ⟨tick j,by rcases member with rfl|rfl|rfl|rfl <;> exact (bad.firingAt ctx.valid).action _ (.head _)⟩

theorem keyHidden {ex i σ d} (ctx : Context ex) (fire : Fire ex i (ruleAt 116) σ) (reg : Registered ex (Q d))
    (known : Q (V σ "x2") = Q (sk d)) : False := by
  let p := (ruleAt 116).premises.getD 1 noFact
  have dirty := dirtyVariable (symbol := keyMark) (guard := exactArgs [Q d]) (σ := σ) (p := p) (t := .var (mv "x2"))
    (v := mv "x2") (args := [d]) (laws _ (.inl rfl) _) columns (by decide +kernel) (by decide +kernel) known (decide_eq_true rfl)
  obtain ⟨ep,found,τ,u,_,made,hit⟩ := earlier keyMark _ _ columns ctx.valid fire p (.tail _ (.head _)) dirty
  change ep ∈ [(ruleAt 15,Site.variable (mv "status.1")),site keyMark 71,site keyMark 72,site keyMark 101,site keyMark 102] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  · exact hit (cleanLiteral _ (.inl rfl) _ ctx made)
  all_goals have same := (List.cons.inj (arguments_of_hit hit)).1
  · exact trusted ctx reg (same ▸ leaking 71 (by decide) ctx made)
  · exact trusted ctx reg (same ▸ leaking 72 (by decide) ctx made)
  · exact trusted ctx reg (same ▸ leaking 101 (by decide) ctx made)
  · exact trusted ctx reg (same ▸ leaking 102 (by decide) ctx made)

theorem predicate {ex i σ} (n : Nat) (member : n ∈ [29,33,37]) (ctx : Context ex) (fire : Fire ex i (ruleAt n) σ) :
    Q ((TArg n 0).inst σ) = Q ((TArg n 1).inst σ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have built (j : Nat) (hj : j < 2) : ((TArg n j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => rcases member with rfl|rfl|rfl <;> decide +kernel
  have seen := (fire.firingAt ctx.valid).action (act0 n) (by rcases member with rfl|rfl|rfl <;> exact .head _)
  have eq := ctx.adm.2 deep.restrictions[4] (List.getElem_mem ..) ctx.θ ctx.sorted (tick i) _ (built 0 (by decide)) _ (built 1 (by decide))
  apply Msg.cls_eq_iff.mpr
  rcases member with rfl|rfl|rfl <;> exact eq seen

end
end OCSPS.Accountability
