import External.tls13_draft21.Shared.Handshake.State

namespace TLS13Draft21.Identity
open Tamarin.Semantics

structure Record (α : Type) where
  tid : α
  actor : α
  role : α
  peer : α
  status : α

def Record.map (f : α → β) (r : Record α) : Record β :=
  ⟨f r.tid, f r.actor, f r.role, f r.peer, f r.status⟩

def tracks (s : String) : Bool :=
  ["F_State_C3","F_State_C4","L_State_C4","F_State_S4","L_State_S4"].contains s

def view (pub : String → α) (f : Fact α) : Record α :=
  let arg := fun i => f.args[i]?.getD (pub "")
  ⟨arg 0,arg 1, pub (if ["F_State_S4","L_State_S4"].contains f.name then "server" else "client"),
    arg 2,arg 25⟩

def mode (pub : String → α) (f : Fact α) :=
  if f.name = "F_State_C3" then f.args[15]?.getD (pub "") else pub ""

abbrev lit (x : String) : Q := cls (.pub x.toUTF8)
abbrev ground (σ : GSubst FV PV) (v : Record TheoryTerm) := v.map (State.inst σ)
abbrev fixed : TheoryTerm := .app "pair" [.pub "0",.pub "auth"]

theorem natural (σ : GSubst FV PV) (f : Fact TheoryTerm) :
    view lit (f.inst sig.equations σ) = ground σ (view .pub f) ∧
    mode lit (f.inst sig.equations σ) = State.inst σ (mode .pub f) := by
  have eq (i : Nat) : (f.inst sig.equations σ).args[i]?.getD (lit "") =
      State.inst σ (f.args[i]?.getD (.pub "")) := by
    simp only [Fact.inst,List.getElem?_map]
    cases f.args[i]? <;> rfl
  constructor
  · simp only [view,eq]
    rfl
  · simp only [mode,eq,show (f.inst sig.equations σ).name = f.name from rfl]
    split <;> rfl

abbrev GTrace := Trace FV PV sig.equations
noncomputable abbrev idFact (n : String) (v : Record Q) (a b : M) :=
  row n [v.tid,v.actor,v.role,MsgE.applySym "pair" [v.peer,cls (pair a b)]]

def Witness (tr : GTrace) (i : Rat) (v : Record Q) (p : M) : Prop :=
  (∃ (a : M), a.Built sig ∧ ∃ k, tr.actionOccursAt (idFact "CIdentity" v a p) k ∧ k < i) ∨
  (∃ (a : M), a.Built sig ∧ ∃ k, tr.actionOccursAt (idFact "CIdentityPost" v a p) k ∧
    v.role = lit "server" ∧ cls p = lit "auth" ∧ (k < i ∨ k = i))

def Known (tr : GTrace) (i : Rat) (v : Record Q) :=
  ∀ a b : M, a.Built sig → v.status = cls (pair a b) → Witness tr i v b

def Held (tr : GTrace) (i : Rat) (f : GFact FV PV sig.equations) :=
  tracks f.name = true →
    Known tr i (view lit f) ∧
    (mode lit f = lit "na" → (view lit f).status = cls (pair (.pub "0".toUTF8) (.pub "auth".toUTF8)))

def authEvent (s : String) (v : Record TheoryTerm) : Fact TheoryTerm :=
  ⟨s,false,[v.tid,v.actor,v.role,.app "pair" [v.peer,v.status]]⟩

/-- State updates either preserve both status fields or change only the
local one. A full client handshake uses the non-PSK status. -/
def carries (v : Record TheoryTerm) (p : Fact TheoryTerm) :=
  let w := view .pub p
  let a := component w.status 0
  let b := component w.status 1
  let s := component v.status 0
  tracks p.name && w.tid == v.tid && w.actor == v.actor && w.role == v.role && w.peer == v.peer &&
    (w.status == v.status ||
      (w.status == .app "pair" [a,b] && a.declared sig && v.status == .app "pair" [s,b]) ||
      (mode .pub p == .pub "na" && v.status == .app "pair" [s,.pub "auth"]))

def covered (r : Rule) (now : Bool) (v : Record TheoryTerm) :=
  (!now && r.actions.contains (authEvent "CIdentity" v)) ||
  (r.actions.contains (authEvent "CIdentityPost" v) && v.role == .pub "server" &&
    v.status == .app "pair" [component v.status 0,.pub "auth"]) ||
  r.premises.any (carries v)

def outCheck (r : Rule) (f : Fact TheoryTerm) :=
  let w := view .pub f
  !tracks f.name || (covered r false w &&
    (f.name != "F_State_C3" || w.status == fixed ||
      r.actions.contains ⟨"Neq",false,[mode .pub f,.pub "na"]⟩))

def actionCheck (r : Rule) (f : Fact TheoryTerm) :=
  let arg := fun i => f.args[i]?.getD (.pub "")
  let t := arg 3
  let u := component t 1
  let v := component u 1
  let w := component v 1
  let s := component w 0
  f.name != "RPostHS" ||
    (f.args == [arg 0,arg 1,arg 2,packed (component t 0) (component u 0) (component v 0) s (component w 1)] &&
      covered r true ⟨arg 0,arg 1,arg 2,component v 0,s⟩)

def check (r : Rule) := r.conclusions.all (outCheck r) && r.actions.all (actionCheck r)

variable {tr : GTrace} {i : Rat} {σ : GSubst FV PV}

private theorem replaceStatus {v : Record Q} {a b s : M}
    (prior : Known tr i v) (built : a.Built sig) (old : v.status = cls (pair a b)) :
    Known tr i {v with status := cls (pair s b)} := by
  intro x y _ eq
  have same := (pairParts eq).2
  have move (n : String) (u : M) : idFact n v u b =
      idFact n {v with status := cls (pair s b)} u y := by
    simp only [idFact,pairClassCong (a := u) (c := u) rfl same]
  rcases prior a b built old with ⟨u,hu,t,h,lt⟩ | ⟨u,hu,t,h,role,p,lt⟩
  · exact .inl ⟨u,hu,t,move _ _ ▸ h,lt⟩
  · exact .inr ⟨u,hu,t,move _ _ ▸ h,role,same.symm.trans p,lt⟩

private theorem carry {v : Record TheoryTerm} {p : Fact TheoryTerm}
    (sorted : σ.RespectsSorts sig) (prev : Held tr i (p.inst sig.equations σ))
    (h : carries v p = true) : Known tr i (ground σ v) := by
  simp only [carries,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨sel,tid⟩,actor⟩,role⟩,peer⟩,status⟩ := h
  obtain ⟨known,guard⟩ := prev sel
  rw [(natural σ p).1] at known guard
  rw [(natural σ p).2] at guard
  let w := view Term.pub p
  have changeFields : ground σ v = {ground σ w with status := State.inst σ v.status} := by
    simp only [ground,Record.map,w,tid,actor,role,peer]
  rw [changeFields]
  rcases status with (same | ⟨⟨old,decl⟩,new⟩) | ⟨modeEq,new⟩
  · rw [← same]
    exact known
  · rw [new]
    exact replaceStatus (a := (component w.status 0).inst σ) (b := (component w.status 1).inst σ)
      (s := (component v.status 0).inst σ) known (Term.inst_built ok.natsyms sorted _ decl)
      (congrArg (State.inst σ) old)
  · rw [modeEq] at guard
    rw [new]
    exact replaceStatus (s := (component v.status 0).inst σ) known (.pub _) (guard rfl)

private theorem auth_eq (n : String) (v : Record TheoryTerm) {a b : M}
    (eq : (ground σ v).status = cls (pair a b)) :
    (authEvent n v).inst sig.equations σ = idFact n (ground σ v) a b := by
  unfold idFact
  rw [← eq]
  simp only [authEvent,Fact.inst, List.map_cons,List.map_nil,Term.inst_app,Msg.cls_app]
  rfl

variable {T : Theory} {r : Rule} {t : Rat}

private theorem fromRule (fire : FiringAt (model T) tr t r σ)
    (prev : ∀ p ∈ r.premises, Held tr i (p.inst sig.equations σ))
    (now : Bool) (bound : if now then t = i else t < i)
    {v : Record TheoryTerm} (check : covered r now v = true) :
    Known tr i (ground σ v) := by
  simp only [covered,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    Bool.not_eq_true',beq_iff_eq,List.any_eq_true] at check
  rcases check with (⟨rfl,here⟩ | ⟨⟨here,role⟩,status⟩) | ⟨p,hp,inherit⟩
  · intro a b ha eq
    have act := fire.action _ here
    rw [auth_eq _ _ eq] at act
    exact .inl ⟨a,ha,t,act,bound⟩
  · intro a b ha eq
    have act := fire.action _ here
    rw [auth_eq _ _ eq] at act
    have fields : cls (pair a b) = cls (pair ((component v.status 0).inst σ) (.pub "auth".toUTF8)) :=
      eq.symm.trans (congrArg (State.inst σ) status)
    exact .inr ⟨a,ha,t,act,congrArg (State.inst σ) role,(pairParts fields).2,
      by cases now; exact .inl bound; exact .inr bound⟩
  · exact carry fire.1 (prev p hp) inherit

def NoEqual (tr : GTrace) :=
  ∀ t, ¬tr.actionOccursAt (row "Neq" [lit "na",lit "na"]) t

private theorem toState (fire : FiringAt (model T) tr t r σ)
    (neq : NoEqual tr) (bound : t < i)
    (prev : ∀ p ∈ r.premises, Held tr i (p.inst sig.equations σ))
    {f} (check : outCheck r f = true) : Held tr i (f.inst sig.equations σ) := by
  intro selected
  change tracks f.name = true at selected
  simp only [outCheck,selected,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne,beq_iff_eq,List.contains_iff_mem] at check
  rw [(natural σ f).1,(natural σ f).2]
  refine ⟨fromRule fire prev false bound check.1, ?_⟩
  intro guard
  rcases check.2 with (diff | known) | event
  · simp [mode,diff] at guard
    exact False.elim (different (by decide : "" ≠ "na") guard)
  · exact congrArg (State.inst σ) known
  · have act := fire.action _ event
    change tr.actionOccursAt (row "Neq" [State.inst σ (mode Term.pub f),lit "na"]) t at act
    rw [guard] at act
    exact False.elim (neq t act)

private theorem beforeState {ex : Execution FV PV sig.equations}
    (valid : ex.Valid sig (model T).protocolAndDeductionRules)
    (neq : NoEqual ex.trace)
    (checks : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    (k : Nat) (hk : k < ex.seq.length) (lt : ((k+1 : Nat) : Rat) < i) :
    ∀ f ∈ ex.seq[k].1.conclusions, Held ex.trace i f := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨s,hs,τ,sorted,same⟩ := followsSteps_instance valid.2.1 (k := k) hk
    have fire : Execution.Fired (model T) ex k s τ := ⟨sorted,hk,same⟩
    intro f hf
    rw [same] at hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    apply toState (fire.firingAt valid) neq lt _
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks s hs)).1 a ha)
    intro p hp
    have member : p.inst sig.equations τ ∈ ex.seq[k].1.premises := by
      rw [same]
      exact List.mem_map_of_mem hp
    rcases Execution.earlier_conclusion valid.2.1 _ hk member with empty | ⟨j,hj,h⟩
    · rw [valid.1] at empty
      exact False.elim (Multiset.not_toSet_empty _ empty)
    · apply ih j hj (by omega) _ _ h
      exact Std.lt_trans (by exact_mod_cast (show j+1 < k+1 by omega)) lt

variable {tid actor role hs rms peer status m a b : M}

private theorem fromAction {x y z h k p u t : TheoryTerm}
    (known : Known tr i (ground σ ⟨x,y,z,p,u⟩))
    (eq : [x,y,z,packed h k p u t].map (State.inst σ) =
      (post tid actor role hs rms peer status m).args)
    (built : a.Built sig) (pairEq : cls status = cls (pair a b)) :
    Witness tr i ⟨cls tid,cls actor,cls role,cls peer,cls status⟩ b := by
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨tidEq,actorEq,roleEq,packet⟩ := eq
  simp only [State.inst,packed,Term.inst_app,List.map_cons,List.map_nil] at packet
  obtain ⟨hp,tail⟩ := pairParts (pairParts (pairParts packet).2).2
  have ep : State.inst σ p = cls peer := hp
  have eu : State.inst σ u = cls status := (pairParts tail).1
  simp only [ground,Record.map,tidEq,actorEq,roleEq,ep,eu] at known
  exact known _ _ built pairEq

theorem witness (valid : IsTrace sig (model T).protocolAndDeductionRules tr)
    (neq : NoEqual tr)
    (checks : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    (seen : tr.actionOccursAt (post tid actor role hs rms peer status m) i)
    (built : a.Built sig) (pairEq : cls status = cls (pair a b)) :
    Witness tr i ⟨cls tid,cls actor,cls role,cls peer,cls status⟩ b := by
  obtain ⟨ex,hv,rfl⟩ := valid
  obtain ⟨ep,he,τ,k,fire,time,eq⟩ := Execution.fired_of_action (T := model T) hv seen
  have hk := fire.within
  have prior : ∀ p ∈ ep.1.premises, Held ex.trace i (p.inst sig.equations τ) := by
    intro p hp
    have mem : p.inst sig.equations τ ∈ ex.seq[k].1.premises := by
      rw [fire.same]
      exact List.mem_map_of_mem hp
    rcases Execution.earlier_conclusion hv.2.1 _ fire.within mem with empty | ⟨j,hj,h⟩
    · rw [hv.1] at empty
      exact False.elim (Multiset.not_toSet_empty _ empty)
    · apply beforeState (T := T) hv neq checks j (by omega) _ _ h
      rw [time]
      exact_mod_cast (show j+1 < k+1 by omega)
  obtain ⟨r, hr, rest⟩ := List.mem_flatMap.mp he
  obtain ⟨f, member, rfl⟩ := List.mem_map.mp rest
  obtain ⟨hf, name⟩ := List.mem_filter.mp member
  change (f.name == "RPostHS") = true at name
  have localCheck := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checks r hr)).2 f hf
  simp only [actionCheck,beq_iff_eq.mp name,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq] at localCheck
  have known := fromRule (fire.firingAt hv) prior true time.symm localCheck.2
  apply fromAction (hs := hs) (rms := rms) (m := m) (h := component (f.args[3]?.getD (.pub "")) 0)
    (k := component (component (f.args[3]?.getD (.pub "")) 1) 0)
    (t := component (component (component (component (f.args[3]?.getD (.pub "")) 1) 1) 1) 1)
    known _ built pairEq
  rw [← localCheck.1]
  exact congrArg Fact.args eq

theorem idRow (n : String) (tid actor role peer status a b : M) :
    idFact n ⟨cls tid,cls actor,cls role,cls peer,cls status⟩ a b =
      row n [cls tid,cls actor,cls role,cls (pair peer (pair a b))] := by
  unfold idFact
  congr 1
  exact congrArg (fun x => [cls tid,cls actor,cls role,x])
    (Msg.cls_app (E := sig.equations) "pair" [peer,pair a b]).symm

#tamarin_check_axioms witness

end TLS13Draft21.Identity
