import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Hidden
import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.UserStep
import TamarinDyLean.ProtocolProofs.LinearStages

/-! The responder's nonce is shown once. A commitment state is made only by the step that draws
its nonce, and it is that step's only commitment state, so all commitment states with one nonce
are the same fact, and only one step consumes it. The responder's final step descends from such
a step, which also received the nonce that the responder kept. -/

namespace BLE_SC_JW_NC_PE_OOB.Reveal
open Tamarin.Semantics Basics Runs Flow Confirm Modes Secrecy Hidden
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! The check. -/

def varOf : Option TheoryTerm → Option Var
  | some (.var y) => some y
  | _ => none

theorem varOfSome : {o : Option TheoryTerm} → {y : Var} → varOf o = some y → o = some (.var y)
  | some (.var _), _, rfl => rfl

def freshAt14 (r : Rule) (c : Fact TheoryTerm) : Bool :=
  match varOf c.args[14]? with
  | some y => r.premises.contains (frFact y)
  | none => false

def commitOK (r : Rule) : Bool :=
  r.conclusions.all (fun c => !l14Names.contains c.name ||
    (decide (r.conclusions.countP (·.name == c.name) ≤ 1) && freshAt14 r c &&
      r.conclusions.all (fun d => !l14Names.contains d.name || d.name == c.name)))

def freshVar : Option TheoryTerm → Bool
  | some (.var y) => y.sort == .fresh
  | _ => false

def consumeOK (r : Rule) : Bool :=
  r.premises.all (fun p => !l14Names.contains p.name || (!p.persistent && freshVar p.args[14]?))

theorem checkedCommit : rules.all commitOK = true := by decide +kernel
theorem checkedConsume : rules.all consumeOK = true := by decide +kernel

/-! Commitment states. -/

theorem producerMem {s : String} {ep : Rule × Fact TheoryTerm} (h : ep ∈ T.producers s) :
    ep.1 ∈ rules ∧ ep.2 ∈ ep.1.conclusions ∧ ep.2.name = s := by
  unfold Theory.producers at h
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨hc,hn⟩ := List.mem_filter.mp hc
  exact ⟨hr,hc,beq_iff_eq.mp hn⟩

theorem commitShape {r : Rule} (hr : r ∈ rules) {c : Fact TheoryTerm} (hc : c ∈ r.conclusions)
    (hn : l14Names.contains c.name = true) :
    r.conclusions.countP (·.name == c.name) ≤ 1 ∧ (∃ y : Var, c.args[14]? = some (.var y) ∧ frFact y ∈ r.premises) ∧
    ∀ d ∈ r.conclusions, l14Names.contains d.name = true → d.name = c.name := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkedCommit r hr) c hc
  simp only [hn,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨count,fresh⟩,same⟩ := h
  refine ⟨count,?_,fun d hd hdn => ?_⟩
  · unfold freshAt14 at fresh
    split at fresh
    · rename_i y hy
      exact ⟨y,varOfSome hy,List.contains_iff_mem.mp fresh⟩
    · contradiction
  · have := List.all_eq_true.mp same d hd
    simp only [hdn,Bool.not_true,Bool.false_or,beq_iff_eq] at this
    exact this

theorem consumeShape {r : Rule} (hr : r ∈ rules) {p : Fact TheoryTerm} (hp : p ∈ r.premises)
    (hn : l14Names.contains p.name = true) :
    p.persistent = false ∧ ∃ y : Var, p.args[14]? = some (.var y) ∧ y.sort = .fresh := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkedConsume r hr) p hp
  simp only [hn,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at h
  refine ⟨h.1,?_⟩
  have h2 := h.2
  unfold freshVar at h2
  split at h2
  · rename_i y hy
    exact ⟨y,hy,beq_iff_eq.mp h2⟩
  · contradiction

theorem lookupMap (names : List String) (s : String) :
    (names.map (·,[14])).lookup s = if names.contains s then some [14] else none := by
  induction names with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.lookup_cons,List.contains_cons]
    by_cases h : s = a
    · simp [h]
    · have hb : (s == a) = false := beq_false_of_ne h
      simp [hb,ih]

theorem selectL14 {p : Fact TheoryTerm} {t : TheoryTerm} (h : t ∈ Exposure.select l14Cols p) :
    l14Names.contains p.name = true ∧ p.args[14]? = some t := by
  unfold Exposure.select l14Cols at h
  rw [lookupMap] at h
  by_cases hc : l14Names.contains p.name = true
  · simp only [hc,↓reduceIte,Option.getD_some] at h
    exact ⟨hc,by simpa using h⟩
  · have hc' : (l14Names.contains p.name = true) = False := eq_false hc
    simp only [hc',↓reduceIte,Option.getD_none] at h
    simp at h

section
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- A commitment state that a step consumes was made by a step that drew its nonce. -/
theorem l14Origin {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) {p : Fact TheoryTerm}
    (hp : p ∈ r.premises) (hn : l14Names.contains p.name = true) {x : Q} (hx : (p.inst E σ).args[14]? = some x) :
    ∃ j r' τ, Fired ex j r' τ ∧ r' ∈ rules ∧ (⟨"Fr",false,[x]⟩ : GFact FV PV E) ∈ (r'.inst E τ).premises ∧
      ∃ c ∈ r'.conclusions, c.inst E τ = p.inst E σ ∧
        ∀ d ∈ r'.conclusions, l14Names.contains d.name = true → d.name = p.name := by
  obtain ⟨ep,hep,τ,j,_,f,e⟩ := fire.origin valid p hp
  obtain ⟨hr',hc,hcn⟩ := producerMem hep
  obtain ⟨_,⟨y,hy,fy⟩,same⟩ := commitShape hr' hc (hcn ▸ hn)
  have xv : cls (τ y) = x := Option.some.inj ((argOf hy τ).symm.trans ((col e 14).trans hx))
  refine ⟨j,ep.1,τ,f,hr',?_,ep.2,hc,e,fun d hd hdn => (same d hd hdn).trans hcn⟩
  have := List.mem_map_of_mem (f := Fact.inst E τ) fy
  rw [frInst,xv] at this
  exact this

include valid in
/-- The nonce of a consumed commitment state was drawn with that state. -/
theorem l14Alloc {i : Nat} {r : Rule} {σ : GSubst FV PV} (fire : Fired ex i r σ) {p : Fact TheoryTerm}
    (hp : p ∈ r.premises) (hn : l14Names.contains p.name = true) {x : Q} (hx : (p.inst E σ).args[14]? = some x) :
    ∃ s ∈ l14Names, Execution.AllocatedWith ex s x := by
  obtain ⟨j,r',τ,f,_,fr,c,hc,ec,_⟩ := l14Origin valid fire hp hn hx
  refine ⟨p.name,List.contains_iff_mem.mp hn,j,f.within,?_,c.inst E τ,?_,?_⟩
  · rw [f.same]; exact fr
  · rw [f.same]; exact List.mem_map_of_mem hc
  · rw [ec]; rfl

include valid in
/-- Two steps that consume commitment states with one nonce are the same step. -/
theorem l14Unique {i j : Nat} {r r' : Rule} {σ σ' : GSubst FV PV} (a : Fired ex i r σ) (b : Fired ex j r' σ')
    (hr : r ∈ rules) (hr' : r' ∈ rules) {p p' : Fact TheoryTerm} (hp : p ∈ r.premises) (hp' : p' ∈ r'.premises)
    (hn : l14Names.contains p.name = true) (hn' : l14Names.contains p'.name = true) {x : Q}
    (hx : (p.inst E σ).args[14]? = some x) (hx' : (p'.inst E σ').args[14]? = some x) : i = j := by
  obtain ⟨_,_,τa,fa,_,fra,_,_,_,alla⟩ := l14Origin valid a hp hn hx
  obtain ⟨_,rb,τb,fb,_,frb,cb,hcb,ecb,_⟩ := l14Origin valid b hp' hn' hx'
  have same := fa.sameAllocation fb valid clean rfl fra frb
  have mem : cb.inst E τb ∈ (rb.inst E τb).conclusions := List.mem_map_of_mem hcb
  rw [← same] at mem
  obtain ⟨d,hd,ed⟩ := List.mem_map.mp mem
  have dn : d.name = p'.name := congrArg (fun g : GFact FV PV E => g.name) (ed.trans ecb)
  have names : p'.name = p.name := dn.symm.trans (alla d hd (dn ▸ hn'))
  have single : LinearStages.Single ex p.name (·[14]? = some x) := by
    apply LinearStages.transfer valid (LinearStages.fresh valid clean x)
    intro ep hep k τ _ next
    obtain ⟨hr',hc,hcn⟩ := producerMem hep
    obtain ⟨count,⟨y,hy,fy⟩,_⟩ := commitShape hr' hc (hcn ▸ hn)
    have xv : cls (τ y) = x := Option.some.inj ((argOf hy τ).symm.trans next)
    refine ⟨hcn ▸ count,frFact y,fy,rfl,rfl,?_⟩
    rw [frInst,xv]
  exact LinearStages.unique single a b hp hp' (consumeShape hr hp hn).1 (consumeShape hr' hp' hn').1 rfl names hx hx'

end

/-! The responder's run. -/

section
variable {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)

private abbrev fv (s : String) : TheoryTerm := .var ⟨s,.fresh⟩

include adm valid in
/-- The responder's final step descends from the step that showed its nonce. That step consumed
the commitment state with the nonce and received the nonce that the responder kept. -/
theorem respReveal {k : Nat} {τ : GSubst FV PV} (ρ : Fired ex k R[128] τ) :
    ∃ j r σ, Fired ex j r σ ∧ r ∈ rules ∧ (∃ p ∈ r.premises, l14Names.contains p.name = true ∧
      (p.inst E σ).args[14]? = some (cls (fr τ "Nb"))) ∧ ∃ q ∈ r.premises, ∃ a b : M,
      (q.inst E σ).name = "In" ∧ (q.inst E σ).args[0]? = some (cls (pair a (pair b (v τ "Na")))) := by
  obtain ⟨d,hd,π,_,_,g,e⟩ := ρ.origin valid R[128].premises[1] (List.getElem_mem ..)
  change d ∈ [(R[49],R[49].conclusions[0]),(R[63],R[63].conclusions[0]),(R[100],R[100].conclusions[1]),
    (R[101],R[101].conclusions[1]),(R[102],R[102].conclusions[1]),(R[103],R[103].conclusions[1]),
    (R[109],R[109].conclusions[0]),(R[111],R[111].conclusions[0]),(R[125],R[125].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have nb15 := link e 15 (s := fv "Nb") (t := fv "Nb") rfl rfl
    have na14 := link e 14 (s := mv "Na") (t := mv "Na") rfl rfl
    obtain ⟨d,hd,π',j',_,g',e'⟩ := g.origin valid R[49].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[47],R[47].conclusions[1])] at hd
    obtain rfl := List.mem_singleton.mp hd
    have nb := (link e' 15 (s := fv "Nb") (t := fv "Nb") rfl rfl).trans nb15
    have na := (link e' 14 (s := mv "Na") (t := mv "Na") rfl rfl).trans na14
    refine ⟨j',R[47],π',g',ruleMem 47 (by decide),⟨R[47].premises[0],List.getElem_mem ..,by decide,?_⟩,
      R[47].premises[1],List.getElem_mem ..,v π' "MacAddI",v π' "MacAddR",rfl,?_⟩
    · rw [argOf (t := fv "Nb") rfl π']
      exact congrArg some nb
    · rw [argOf (t := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",mv "Na"]]) rfl π']
      exact congrArg some (pairCongr rfl (pairCongr rfl na))
  · have nb15 := link e 15 (s := fv "Nb") (t := fv "Nb") rfl rfl
    have na14 := link e 14 (s := mv "Na") (t := mv "Na") rfl rfl
    obtain ⟨d,hd,π',_,_,g',e'⟩ := g.origin valid R[63].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[61],R[61].conclusions[1])] at hd
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨d,hd,π'',j'',_,g'',e''⟩ := g'.origin valid R[61].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[59],R[59].conclusions[2])] at hd
    obtain rfl := List.mem_singleton.mp hd
    have nb := (link e'' 15 (s := fv "Nb") (t := fv "Nb") rfl rfl).trans
      ((link e' 15 (s := fv "Nb") (t := fv "Nb") rfl rfl).trans nb15)
    have na := (link e'' 14 (s := mv "Na") (t := mv "Na") rfl rfl).trans
      ((link e' 14 (s := mv "Na") (t := mv "Na") rfl rfl).trans na14)
    refine ⟨j'',R[59],π'',g'',ruleMem 59 (by decide),⟨R[59].premises[0],List.getElem_mem ..,by decide,?_⟩,
      R[59].premises[1],List.getElem_mem ..,v π'' "MacAddI",v π'' "MacAddR",rfl,?_⟩
    · rw [argOf (t := fv "Nb") rfl π'']
      exact congrArg some nb
    · rw [argOf (t := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",mv "Na"]]) rfl π'']
      exact congrArg some (pairCongr rfl (pairCongr rfl na))
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · have nb15 := link e 15 (s := fv "Nb") (t := fv "Nb") rfl rfl
    have na14 := link e 14 (s := mv "Na") (t := mv "Na") rfl rfl
    obtain ⟨d,hd,π',j',_,g',e'⟩ := g.origin valid R[103].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[90],R[90].conclusions[1])] at hd
    obtain rfl := List.mem_singleton.mp hd
    have nb := (link e' 15 (s := fv "Nb") (t := fv "Nb") rfl rfl).trans nb15
    have na := (link e' 14 (s := mv "Na") (t := mv "Na") rfl rfl).trans na14
    refine ⟨j',R[90],π',g',ruleMem 90 (by decide),⟨R[90].premises[0],List.getElem_mem ..,by decide,?_⟩,
      R[90].premises[1],List.getElem_mem ..,v π' "MacAddI",v π' "MacAddR",rfl,?_⟩
    · rw [argOf (t := fv "Nb") rfl π']
      exact congrArg some nb
    · rw [argOf (t := .app "pair" [mv "MacAddI",.app "pair" [mv "MacAddR",mv "Na"]]) rfl π']
      exact congrArg some (pairCongr rfl (pairCongr rfl na))
  · exact (respPEi adm valid g).elim
  · exact (Network.neverFires valid g (by decide)).elim
  · exact (Columns.neverFires valid g (by decide)).elim

include adm valid in
/-- When the responder finishes, it never recorded `'DisplayOnly'` for its peer: it finished
Just Works with a `'NoInputNoOutput'` peer, numeric comparison, or passkey entry with a
`'KeyboardOnly'` peer. -/
theorem respNotDisplayOnly {k : Nat} {τ : GSubst FV PV} (ρ : Fired ex k R[128] τ) : ¬ UserStep.DisplayOnlyPeer ex := by
  rintro ⟨_,κ,rB,pB,hpB,gB,pBn,pBc⟩
  obtain ⟨_,_,f14⟩ := respAnchor valid ρ R[128].premises[1] (List.getElem_mem ..) (by decide)
  have cB := respC2 adm valid f14 gB pB hpB pBn pBc
  obtain ⟨d,hd,π,_,_,g,_⟩ := ρ.origin valid R[128].premises[1] (List.getElem_mem ..)
  change d ∈ [(R[49],R[49].conclusions[0]),(R[63],R[63].conclusions[0]),(R[100],R[100].conclusions[1]),
    (R[101],R[101].conclusions[1]),(R[102],R[102].conclusions[1]),(R[103],R[103].conclusions[1]),
    (R[109],R[109].conclusions[0]),(R[111],R[111].conclusions[0]),(R[125],R[125].conclusions[1])] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨d,hd,_,_,_,g47,_⟩ := g.origin valid R[49].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[47],R[47].conclusions[1])] at hd
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨d,hd,_,_,_,g',_⟩ := g47.origin valid R[47].premises[0] (List.getElem_mem ..)
    change d ∈ [(R[21],R[21].conclusions[1]),(R[23],R[23].conclusions[1]),(R[24],R[24].conclusions[1]),(R[25],R[25].conclusions[1]),(R[26],R[26].conclusions[1]),(R[27],R[27].conclusions[1]),(R[28],R[28].conclusions[1]),(R[29],R[29].conclusions[1]),(R[30],R[30].conclusions[1]),(R[31],R[31].conclusions[1]),(R[32],R[32].conclusions[1]),(R[33],R[33].conclusions[1]),(R[34],R[34].conclusions[1])] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Columns.neverFires valid g' (by decide)
    all_goals try exact Network.neverFires valid g' (by decide)
    have c := respC2 adm valid f14 g' R[34].premises[0] (List.getElem_mem ..) (by decide)
      (t := .pub "NoInputNoOutput") rfl
    exact absurd (litInj _ _ (c.trans cB.symm)) (by decide)
  · have c := respC2 adm valid f14 g R[63].premises[0] (List.getElem_mem ..) (by decide)
      (t := mv "IOCapabilityI") rfl
    have nc := Columns.value valid g R[63].premises[0] (List.getElem_mem ..)
      (e := ("NC_State_Res_ReDisplayed",2,Columns.nc)) (by decide) rfl (t := mv "IOCapabilityI") rfl
    exact notNC nc (c.trans cB.symm) (by decide) (by decide)
  · exact Network.neverFires valid g (by decide)
  · exact Network.neverFires valid g (by decide)
  · exact Network.neverFires valid g (by decide)
  · have c := respC2 adm valid f14 g R[103].premises[0] (List.getElem_mem ..) (by decide)
      (t := .pub "KeyboardOnly") rfl
    exact absurd (litInj _ _ (c.trans cB.symm)) (by decide)
  · exact respPEi adm valid g
  · exact Network.neverFires valid g (by decide)
  · exact Columns.neverFires valid g (by decide)

end

end BLE_SC_JW_NC_PE_OOB.Reveal
