import External.tls13_draft21.Shared.Handshake.Nonces
import External.tls13_draft21.Shared.Handshake.State

namespace TLS13Draft21.Transcript
open Tamarin.Semantics

noncomputable def join (x y : Q) := MsgE.applySym "pair" [x,y]
abbrev lit (x : String) : Q := cls (.pub x.toUTF8)

@[simp] theorem make (x y : M) : cls (pair x y) = join (cls x) (cls y) :=
  Msg.cls_app (E := sig.equations) "pair" [x,y]

theorem parts {a b c d : Q} (h : join a b = join c d) : a = c ∧ b = d := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  obtain ⟨w,rfl⟩ := Quotient.exists_rep d
  exact pairParts ((make x y).trans (h.trans (make z w).symm))

def Hello (m nonce : Q) :=
  ∃ prev tag version rest, m = join prev (join tag (join version (join nonce rest)))

/-- The ServerHello starts the suffix. Later handshake messages have
distinct tags, so the two hello nonces can be recovered unambiguously. -/
inductive Chain (nc ns : Q) : Q → Prop where
  | start {x : Q} (prev : Hello x nc) (version rest : Q) :
      Chain nc ns (join x (join (lit "2") (join version (join ns rest))))
  | more {x : Q} (prev : Chain nc ns x) {tag : Q} (other : tag ≠ lit "2") (rest : Q) :
      Chain nc ns (join x (join tag rest))

theorem same {a b c d x y : Q} (left : Chain a b x) (right : Chain c d y) (equals : x = y) : a = c ∧ b = d := by
  induction left generalizing y with
  | @start x h v t =>
    cases right with
    | start h' _ _ =>
      obtain ⟨p,q,r,s,eq⟩ := h
      obtain ⟨p',q',r',s',eq'⟩ := h'
      exact ⟨(parts (parts (parts (parts (eq.symm.trans ((parts equals).1.trans eq'))).2).2).2).1,
        (parts (parts (parts (parts equals).2).2).2).1⟩
    | more _ diff _ => exact False.elim (diff (parts (parts equals).2).1.symm)
  | more _ other _ ih =>
    cases right with
    | start _ _ _ => exact False.elim (other (parts (parts equals).2).1)
    | more h _ _ => exact ih h (parts equals).1

abbrev left (t : TheoryTerm) := component t 0
abbrev right (t : TheoryTerm) := component t 1
def header (t nonce : TheoryTerm) :=
  t == .app "pair" [left t,.app "pair" [left (right t),.app "pair" [left (right (right t)),
    .app "pair" [nonce,right (right (right (right t)))]]]]

def step (prev : TheoryTerm) : Nat → TheoryTerm → Bool
  | 0,t => t == prev
  | n+1,t => t == prev ||
    (t == .app "pair" [left t,.app "pair" [left (right t),right (right t)]] &&
      ["8","13","11","15","20"].any (fun s => left (right t) == .pub s) &&
      step prev n (left t))

abbrev enc (σ : GSubst FV PV) (x : TheoryTerm) := cls (x.inst σ)

theorem encPair (σ : GSubst FV PV) (x y : TheoryTerm) :
    enc σ (.app "pair" [x,y]) = join (enc σ x) (enc σ y) :=
  make (x.inst σ) (y.inst σ)

theorem headerEq {t n : TheoryTerm} (σ : GSubst FV PV) (h : header t n = true) :
    enc σ t = join (enc σ (left t)) (join (enc σ (left (right t)))
      (join (enc σ (left (right (right t)))) (join (enc σ n) (enc σ (right (right (right (right t)))))))) := by
  unfold header at h
  conv => lhs; rw [beq_iff_eq.mp h]
  simp only [encPair]

theorem extend {prev : TheoryTerm} {nc ns : Q} {σ : GSubst FV PV} {k : Nat}
    (chain : Chain nc ns (enc σ prev)) {t} (checked : step prev k t = true) :
    Chain nc ns (enc σ t) := by
  induction k generalizing t with
  | zero =>
    have eq : t = prev := beq_iff_eq.mp checked
    exact eq.symm ▸ chain
  | succ k ih =>
    simp only [step,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at checked
    rcases checked with rfl | ⟨⟨shape,tag⟩,rest⟩
    · exact chain
    obtain ⟨s,hs,eq⟩ := tag
    have ne : s ≠ "2" := by
      rintro rfl
      contradiction
    rw [shape]
    simp only [encPair]
    apply Chain.more (ih rest)
    rw [eq]
    exact different ne

def start (s : String) := ["F_State_C1","F_State_S1"].contains s
def stages (s : String) := ["F_State_C2a","F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
    "F_State_S2a","F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3",
    "F_State_C4","L_State_C4","F_State_S4","L_State_S4"].contains s
def role (s : String) := if ["F_State_C2a","F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
    "F_State_C4","L_State_C4"].contains s then "client" else "server"
def arg (p : Fact TheoryTerm) (i : Nat) := p.args[i]?.getD (.pub "")
noncomputable def field (p : GFact FV PV sig.equations) (i : Nat) := p.args[i]?.getD (lit "")

theorem atField (σ : GSubst FV PV) (p : Fact TheoryTerm) (i : Nat) :
    field (p.inst sig.equations σ) i = enc σ (arg p i) := by
  simp only [field,Fact.inst,List.getElem?_map,arg]
  cases p.args[i]? <;> rfl

def source (p : Fact TheoryTerm) : Fact TheoryTerm :=
  ⟨"RNonces",false,[arg p 0,arg p 1,.pub (role p.name),.app "pair" [arg p 5,arg p 6]]⟩

def startCheck (r : Rule) (f : Fact TheoryTerm) :=
  header (arg f 4) (arg f 6) &&
    left (right (arg f 4)) == .pub "2" &&
    r.actions.contains (source f) && r.premises.any (fun p =>
      start p.name && arg p 4 == left (arg f 4) && arg p 5 == arg f 5)

def nextCheck (r : Rule) (f : Fact TheoryTerm) :=
  r.premises.any fun p => stages p.name && source p == source f && step (arg p 4) 3 (arg f 4)

def stateCheck (r : Rule) (f : Fact TheoryTerm) :=
  (!start f.name || header (arg f 4) (arg f 5)) &&
  (!stages f.name || startCheck r f || nextCheck r f)

def finish (r : Rule) (a : Fact TheoryTerm) :=
  let v := arg a 3
  a.name != "RRMS" || (a.args == [arg a 0,arg a 1,arg a 2,
    .app "pair" [left v,.app "pair" [left (right v),right (right v)]]] &&
    r.premises.any (fun p => stages p.name && arg p 0 == arg a 0 && arg p 1 == arg a 1 &&
      .pub (role p.name) == arg a 2 && step (arg p 4) 3 (right (right v))))

def check (r : Rule) := r.conclusions.all (stateCheck r) && r.actions.all (finish r)

abbrev Tr := Trace FV PV sig.equations
def Recorded (tr : Tr) (tid actor who nc ns : Q) :=
  ∃ t, tr.actionOccursAt (row "RNonces" [tid,actor,who,join nc ns]) t

def Good (tr : Tr) (f : GFact FV PV sig.equations) :=
  (start f.name = true → Hello (field f 4) (field f 5)) ∧
  (stages f.name = true → Chain (field f 5) (field f 6) (field f 4) ∧
    Recorded tr (field f 0) (field f 1) (lit (role f.name)) (field f 5) (field f 6))

variable {r : Rule} {σ : GSubst FV PV} {tr : Tr}

private theorem fromState {p : Fact TheoryTerm} (pre : Good tr (p.inst sig.equations σ))
    (h : stages p.name = true) :
    Chain (enc σ (arg p 5)) (enc σ (arg p 6)) (enc σ (arg p 4)) ∧
    ∃ t, tr.actionOccursAt ((source p).inst sig.equations σ) t := by
  have data := pre.2 h
  simp only [atField] at data
  obtain ⟨chain, t, seen⟩ := data
  refine ⟨chain,t,?_⟩
  simp only [source, Fact.inst,List.map_cons,List.map_nil]
  rw [← make] at seen
  exact seen

theorem toState
    (pre : ∀ p ∈ r.premises, Good tr (p.inst sig.equations σ))
    (action : ∀ a ∈ r.actions, ∃ t, tr.actionOccursAt (a.inst sig.equations σ) t)
    {f} (out : stateCheck r f = true) : Good tr (f.inst sig.equations σ) := by
  simp only [stateCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at out
  simp only [Good,atField,show (f.inst sig.equations σ).name = f.name from rfl]
  constructor
  · intro s
    have h := out.1.resolve_left (by simp [s])
    exact ⟨_,_,_,_,headerEq σ h⟩
  · intro s
    have result : Chain (enc σ (arg f 5)) (enc σ (arg f 6)) (enc σ (arg f 4)) ∧
        ∃ t, tr.actionOccursAt ((source f).inst sig.equations σ) t := by
      rcases out.2 with (no | first) | next
      · simp [s] at no
      · simp only [startCheck,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,List.any_eq_true] at first
        obtain ⟨⟨⟨init,tag⟩,emitted⟩,p,hp,⟨startP,prev⟩,nc⟩ := first
        refine ⟨?_,action _ emitted⟩
        have hello := (pre p hp).1 startP
        rw [atField,atField,prev,nc] at hello
        rw [headerEq σ init,tag]
        exact .start hello _ _
      · simp only [nextCheck,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at next
        obtain ⟨p,hp,⟨stage,eq⟩,more⟩ := next
        obtain ⟨chain,seen⟩ := fromState (pre p hp) stage
        rw [eq] at seen
        simp only [source,Fact.mk.injEq,true_and,List.cons.injEq,and_true,
          Term.app.injEq] at eq
        obtain ⟨_,_,_,h5,h6⟩ := eq
        rw [h5,h6] at chain
        exact ⟨extend chain more,seen⟩
    obtain ⟨chain,t,act⟩ := result
    exact ⟨chain,t,by rw [← make]; exact act⟩

variable {tid actor who peer rms m : M}

abbrev resumption (tid actor who peer rms m : M) :=
  row "RRMS" [cls tid,cls actor,cls who,cls (pair peer (pair rms m))]

def Found (tr : Tr) (tid actor who m : M) :=
  ∃ x y : M, Chain (cls x) (cls y) (cls m) ∧ Recorded tr (cls tid) (cls actor) (cls who) (cls x) (cls y)

private theorem fromFinish {a : Fact TheoryTerm}
    (pre : ∀ p ∈ r.premises, Good tr (p.inst sig.equations σ))
    (endCheck : finish r a = true)
    (action : a.inst sig.equations σ = resumption tid actor who peer rms m) :
    Found tr tid actor who m := by
  have name : a.name = "RRMS" := congrArg Fact.name action
  simp only [finish,name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,
    List.any_eq_true] at endCheck
  obtain ⟨form,p,hp,⟨⟨⟨stage,thread⟩,party⟩,side⟩,more⟩ := endCheck
  obtain ⟨chain,t,seen⟩ := fromState (pre p hp) stage
  have eq : a.args.map (enc σ) = (resumption tid actor who peer rms m).args := congrArg Fact.args action
  rw [form] at eq
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
  obtain ⟨et,ea,ew,em⟩ := eq
  have last := (pairParts (pairParts (show cls (pair _ (pair _ _)) = cls (pair peer (pair rms m)) from em)).2).2
  refine ⟨(arg p 5).inst σ,(arg p 6).inst σ,?_,t,?_⟩
  · rw [← last]
    exact extend chain more
  · rw [← et,← ea,← ew,← thread,← party,← side,← make]
    exact seen

theorem recorded {T : Theory} (trace : IsTrace sig (model T).protocolAndDeductionRules tr)
    (checked : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    {t} (seen : tr.actionOccursAt (resumption tid actor who peer rms m) t) :
    Found tr tid actor who m := by
  apply Theory.action_invariant (T := model T) trace (Good tr)
    (fun f => f = resumption tid actor who peer rms m → Found tr tid actor who m) _ seen rfl
  rintro _ ⟨s,hs,τ,_,rfl⟩ actions inputs
  have pre (p) (hp : p ∈ s.premises) := inputs (p.inst _ τ) (List.mem_map_of_mem hp)
  obtain ⟨out,act⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked s hs)
  constructor
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact toState pre (fun b hb => actions (b.inst _ τ) (List.mem_map_of_mem hb))
      (List.all_eq_true.mp out p hp)
  · intro f hf eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact fromFinish pre (List.all_eq_true.mp act p hp) eq

#tamarin_check_axioms recorded

end TLS13Draft21.Transcript
