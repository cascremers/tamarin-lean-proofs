import External.tls13_draft21.Shared.Handshake.Finished

namespace TLS13Draft21.Session
open Tamarin.Semantics Transcript

def client (name : String) := name == "F_State_C3"
def atKeys (name : String) := client name || name == "F_State_S3"
def side (c : Bool) := if c then "client" else "server"
-- Use the second component. Some server rules obtain the first from a stream premise.
def tag (c : Bool) := if c then "serverats" else "clientats"
def index (c : Bool) := if c then 22 else 21

abbrev context (c : Bool) (m : M) := pair (.pub (tag c).toUTF8) (digest m)
abbrev traffic (c : Bool) (ms m : M) : M :=
  .app "Expand" [ms, context c m,.pub "32".toUTF8]
abbrev expandKey (k : M) : M :=
  .app "Expand" [k,pair (.pub "adke_wk".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8]

private theorem built {c : Bool} {m : M} (h : m.Built sig) : (context c m).Built sig := by
  refine .app _ _ rfl ?_
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact .pub _
  · exact .app _ _ rfl (by simp [h])

open TamarinDyLean in
theorem agree {c d : Bool} {m n x y : M} (hm : m.Built sig) (hn : n.Built sig)
    (key : cls (expandKey (traffic c x m)) = cls (expandKey (traffic d y n))) :
    c = d ∧ cls m = cls n := by
  have raw := Finished.peel (f := "Expand") (x := traffic c x m) (y := traffic d y n)
    (xs := [pair (.pub "adke_wk".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8])
    (ys := [pair (.pub "adke_wk".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8])
    rfl rfl rfl (ok.respects inj_id key)
  unfold traffic at raw
  rw [vl_app ok.natsyms rfl,vl_app ok.natsyms rfl,app_of_freeSym sig rfl,app_of_freeSym sig rfl] at raw
  have middle := (List.cons.inj (List.cons.inj (Tamarin.node_inj raw).2).2).1
  have equal := (vl_eq_iff ok inj_id (built (c := c) hm) (built (c := d) hn)).mp middle
  have data := pairParts equal
  constructor
  · cases c <;> cases d <;> first | rfl | exact False.elim (different (by decide +kernel) data.1)
  · exact free_application_argument ok (f := "h") (xs := [m]) (ys := [n]) rfl rfl rfl data.2 0 rfl rfl hm hn

def format (f : Fact TheoryTerm) :=
  let c := client f.name
  !atKeys f.name || (stages f.name && role f.name == side c &&
    (arg f 4).declared sig &&
    arg f (index c) == .app "Expand" [arg f 20,
      .app "pair" [.pub (tag c),.app "h" [arg f 4]],.pub "32"])

def rawKey (k : TheoryTerm) : TheoryTerm :=
  .app "Expand" [k,.app "pair" [.pub "adke_wk",.pub "0"],.pub "32"]

def session (r : Rule) (a : Fact TheoryTerm) :=
  a.name != "SessionKey" || r.premises.any (fun p =>
    atKeys p.name && a.args[0]? == some (arg p 0) && a.args[1]? == some (arg p 1) &&
    a.args[4]? == some (.app "pair"
      [left (arg a 4),rawKey (arg p (index (client p.name)))]))

def check (r : Rule) :=
  r.conclusions.all (fun f => stateCheck r f && format f) && r.actions.all (session r)

def Keys (tr : Tr) (f : GFact FV PV sig.equations) :=
  atKeys f.name = true →
    ∃ ms m : M, m.Built sig ∧ field f (index (client f.name)) = cls (traffic (client f.name) ms m) ∧
      Chain (field f 5) (field f 6) (cls m) ∧
      Recorded tr (field f 0) (field f 1) (lit (side (client f.name))) (field f 5) (field f 6)

variable {tr : Tr} {σ : GSubst FV PV}

theorem state {f : Fact TheoryTerm} (sorted : σ.RespectsSorts sig) (shape : format f = true)
    (good : Good tr (f.inst sig.equations σ)) : Keys tr (f.inst sig.equations σ) := by
  intro stage
  change atKeys f.name = true at stage
  simp only [format,stage,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at shape
  obtain ⟨⟨⟨s,who⟩,decl⟩,eq⟩ := shape
  obtain ⟨chain,record⟩ := good.2 s
  refine ⟨(arg f 20).inst σ,(arg f 4).inst σ,Term.inst_built ok.natsyms sorted _ decl,?_,?_,?_⟩
  · change field _ (index (client f.name)) = _
    rw [atField,eq]
    simp only [enc,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil]
    rfl
  · rw [atField σ f 4] at chain
    exact chain
  · rw [show (f.inst sig.equations σ).name = f.name from rfl,who] at record
    exact record

def Data (tr : Tr) (tid actor kw : M) :=
  ∃ (c : Bool) (x y m ms : M), m.Built sig ∧ cls kw = cls (expandKey (traffic c ms m)) ∧
    Chain (cls x) (cls y) (cls m) ∧ Recorded tr (cls tid) (cls actor) (lit (side c)) (cls x) (cls y)

abbrev keyRow (tid actor peer status kr kw : M) :=
  row "SessionKey" [cls tid,cls actor,cls peer,cls status,cls (pair kr kw)]

variable {tid actor peer status kr kw : M}

private theorem fromKey {r : Rule} {a : Fact TheoryTerm}
    (prior : ∀ p ∈ r.premises, Keys tr (p.inst sig.equations σ))
    (ok : session r a = true)
    (eq : a.inst sig.equations σ = keyRow tid actor peer status kr kw) :
    Data tr tid actor kw := by
  have name : a.name = "SessionKey" := congrArg Fact.name eq
  simp only [session,name,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨p,hp,⟨⟨stage,t⟩,who⟩,keys⟩ := ok
  obtain ⟨ms,m,built,value,chain,logged⟩ := prior p hp stage
  have thread : (a.inst sig.equations σ).args[0]? = some (cls tid) := congrArg (fun f => f.args[0]?) eq
  have party : (a.inst sig.equations σ).args[1]? = some (cls actor) := congrArg (fun f => f.args[1]?) eq
  have data : (a.inst sig.equations σ).args[4]? = some (cls (pair kr kw)) := congrArg (fun f => f.args[4]?) eq
  simp only [Fact.inst,List.getElem?_map,t,who,keys,Option.map_some,Option.some.injEq] at thread party data
  simp only [atField,show (p.inst sig.equations σ).name = p.name from rfl] at logged value chain
  refine ⟨client p.name,(arg p 5).inst σ,(arg p 6).inst σ,m,ms,built,?_,chain,?_⟩
  · simp only [rawKey,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil] at data
    apply (pairParts data).2.symm.trans
    exact Msg.cls_eq_iff.mpr (EqE.cong "Expand" []
      [pair (.pub "adke_wk".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8] (Msg.cls_eq_iff.mp value))
  · change enc σ (arg p 0) = cls tid at thread
    change enc σ (arg p 1) = cls actor at party
    rw [thread,party] at logged
    exact logged

variable {T : Theory} {i j : Rat}

theorem extract (trace : IsTrace sig (model T).protocolAndDeductionRules tr)
    (checked : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    (seen : tr.actionOccursAt (keyRow tid actor peer status kr kw) i) : Data tr tid actor kw := by
  apply Theory.action_invariant (T := model T) trace (fun f => Good tr f ∧ Keys tr f)
    (fun f => f = keyRow tid actor peer status kr kw → Data tr tid actor kw) _ seen rfl
  rintro _ ⟨s,hs,τ,sorted,rfl⟩ events inputs
  obtain ⟨outputs,acts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked s hs)
  have pre (p) (hp : p ∈ s.premises) := inputs (p.inst _ τ) (List.mem_map_of_mem hp)
  constructor
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    have ⟨stage,shape⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp outputs p hp)
    have good := toState (r := s) (σ := τ) (fun b hb => (pre b hb).1)
      (fun a ha => events _ (List.mem_map_of_mem ha)) stage
    exact ⟨good,state sorted shape good⟩
  · intro f hf eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact fromKey (fun p hp => (pre p hp).2) (List.all_eq_true.mp acts a ha) eq

def states : IndexedBudget.Fields :=
  [("F_State_C1",0),("F_State_C2a",0),("F_State_C2b",0),("F_State_C2c",0),
   ("F_State_C2d",0),("F_State_C3",0),("F_State_S0",0),("F_State_S1",0),
   ("F_State_S2a",0),("F_State_S2b",0),("F_State_S2c",0),("F_State_S2d",0),("F_State_S3",0)]

theorem unique {tid' peer' status' : M} (trace : IsTrace sig (model T).protocolAndDeductionRules tr)
    (checked : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    (nc : NonceCheck T)
    (budget : ((model T).protocolAndDeductionRules ++ [freshRule]).all
      (IndexedBudget.balanced states [("SessionKey",0)]) = true)
    (one : tr.actionOccursAt (keyRow tid actor peer status kr kw) i)
    (two : tr.actionOccursAt (keyRow tid' actor peer' status' kr kw) j) : i = j := by
  obtain ⟨c,x,y,m,ms,hm,k,h,t,act⟩ := extract (T := T) trace checked one
  obtain ⟨d,x',y',m',ms',hm',k',h',t',act'⟩ := extract (T := T) trace checked two
  obtain ⟨rfl,sameM⟩ := agree hm hm' (k.symm.trans k')
  obtain ⟨hx,hy⟩ := same h h' sameM
  rw [← hx,← hy,← make] at act'
  rw [← make] at act
  have thread := (sameNonces nc trace (tid := tid) (tid2 := tid') (actor := actor)
    (actor2 := actor) (role := .pub (side c).toUTF8) (nonces := pair x y) act act').1
  exact IndexedBudget.uniqueTime (T := model T) _ _ budget nc.clean trace (cls tid')
    (f := keyRow tid actor peer status kr kw) (congrArg some thread) rfl one two

#tamarin_check_axioms unique

end TLS13Draft21.Session
