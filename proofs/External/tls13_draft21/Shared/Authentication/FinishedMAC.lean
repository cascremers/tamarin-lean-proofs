import External.tls13_draft21.Shared.Authentication.Conditions

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.FinishedMAC
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Signed (ttPair)
open Knowledge (visible selected)
open Tamarin.Semantics.ConstructorOccurrence hiding Q

def label (c : Bool) := if c then "clienthts" else "serverhts"
def digestOf (m : TheoryTerm) : TheoryTerm := .app "h" [m]
def derive (x : TheoryTerm) (s : String) (m : TheoryTerm) : TheoryTerm :=
  .app "Expand" [x,ttPair (.pub s) m,.pub "32"]
def raw (c : Bool) (x m : TheoryTerm) :=
  ttPair (derive (derive x (label c) (digestOf m)) "fin" (.pub "0")) (digestOf m)
def mac (c : Bool) (x m : TheoryTerm) : TheoryTerm := .app "hmac" [raw c x m]
def full (m y : TheoryTerm) := ttPair m (ttPair (.pub "20") y)
noncomputable def key (c : Bool) (x m : Q) :=
  Traffic.expand (Traffic.expand x (label c) (Fields.app "h" [m])) "fin" (lit "0")
noncomputable def content (c : Bool) (x m : Q) := join (key c x m) (Fields.app "h" [m])
noncomputable def code (c : Bool) (x m : Q) := Fields.app "hmac" [content c x m]
noncomputable def complete (c : Bool) (x m : Q) := join m (join (lit "20") (code c x m))
def message (x : TheoryTerm) := component (component x 1) 0
def send (p : Fact TheoryTerm) (m : TheoryTerm) : Fact TheoryTerm :=
  let c := Exchange.client p.name
  ⟨"RTranscript",false,[arg p 0,arg p 1,.pub (side c),full m (mac c (arg p 19) m)]⟩
def honest (r : Rule) (x : TheoryTerm) (p : Fact TheoryTerm) :=
  let m := message x
  Flight.mature p.name && Tickets.keyed p.name && Tickets.side p.name == side (Exchange.client p.name) &&
    Transcript.stages p.name && Transcript.role p.name == side (Exchange.client p.name) &&
    x == raw (Exchange.client p.name) (arg p 19) m && Transcript.step (arg p 4) 3 m &&
    r.actions.contains (send p m)
def other (x : TheoryTerm) :=
  let k := component x 0
  let inner := component k 0
  let msg := component x 1
  let tail := component (component k 1) 1
  x == ttPair (derive inner "0" tail) msg ||
    x == ttPair (derive (derive (component inner 0) "fin_keychts"
       (component (component inner 1) 1)) "fin" (.pub "0")) msg
def check (ep : Rule × Site) :=
  match ep.2 with
  | .variable z => ep.1.name == "Reveal_PSK" && z == (⟨"res_psk",.msg⟩ : Var)
  | .application [x] => (ep.1.name == "App_hmac" && x == Inputs.arg "x1") ||
      other x || ep.1.premises.any (honest ep.1 x)
  | _ => false
def checkIn (r : Rule) (p : Fact TheoryTerm) (c : Bool) (m v : TheoryTerm) :=
  Flight.mature p.name && Exchange.client p.name == c && Transcript.stages p.name &&
  Transcript.role p.name == side c && Transcript.step (arg p 4) 3 m &&
  v.declared sig && (mac (!c) (arg p 19) m).declared sig &&
  r.actions.contains ⟨"Eq",false,[v,mac (!c) (arg p 19) m]⟩ &&
  r.premises.any (fun q => (Exposure.select selected q).any (fun t =>
    match v with
    | .var z => ((encode (visible "hmac") t).fields.contains (.variable z))
    | _ => false))
def receiver (r : Rule) (a p : Fact TheoryTerm) :=
  let c := Exchange.client p.name
  let status := component (arg a 3) 1
  a.args == [arg p 0,arg p 1,.pub (side c),ttPair (arg p 2) status] &&
  r.actions.any fun b =>
    let z := arg b 3
    let m := component z 0
    let v := component (component z 1) 1
    b == ⟨"CTranscript",false,[arg p 0,arg p 1,.pub (side c),full m v]⟩ &&
      r.actions.contains ⟨"CNonces",false,[arg p 0,arg p 1,.pub (side c),ttPair (arg p 5) (arg p 6)]⟩ &&
      checkIn r p c m v
def incoming (ep : Rule × Fact TheoryTerm) := ep.1.premises.any (receiver ep.1 ep.2)

structure Layout (T : Theory) : Prop where
  conditions : Conditions.Layout T
  sites : (obligations (visible "hmac") selected (allRules T)).all check = true
  identities : ((theory T).emitters "CIdentity").all incoming = true
  app : (allRules T).filter (·.name == "App_hmac") = [rules[68]]
  release : (allRules T).filter (·.name == "Reveal_PSK") = [R[52]]

theorem encoded (σ : Sub) (x m : TheoryTerm) (s : String) :
    enc σ (derive x s m) = Traffic.expand (enc σ x) s (enc σ m) := by
  simp only [Traffic.expand,derive,ttPair,enc,Term.inst_app,Term.inst_pub,Fields.applied,
    List.map_cons,List.map_nil,Fields.app,join,lit,Transcript.lit]
  rfl

theorem data (σ : Sub) (x m : TheoryTerm) (c : Bool) :
    enc σ (raw c x m) = content c (enc σ x) (enc σ m) := by
  unfold raw content key
  rw [Transcript.encPair,encoded,encoded]
  have h : enc σ (digestOf m) = Fields.app "h" [enc σ m] := Fields.applied "h" [m.inst σ]
  rw [h]
  rfl

theorem digest (σ : Sub) (x m : TheoryTerm) (c : Bool) :
    enc σ (mac c x m) = code c (enc σ x) (enc σ m) := by
  have eq : enc σ (mac c x m) = Fields.app "hmac" [enc σ (raw c x m)] :=
    Fields.applied "hmac" [(raw c x m).inst σ]
  rw [eq,data]
  rfl

theorem expandFields {a b s t x y} (eq : Traffic.expand a s x = Traffic.expand b t y) :
    a = b ∧ s = t := by
  obtain ⟨secret,args⟩ := List.cons.inj (Fields.args rfl eq)
  have name := (Transcript.parts (List.cons.inj args).1).1
  refine ⟨secret,?_⟩
  by_cases same : s = t
  · exact same
  · exact (different same name).elim

theorem injective {a b s t x y} (eq : content s a x = content t b y) :
    a = b ∧ s = t ∧ x = y := by
  obtain ⟨k,h⟩ := Transcript.parts eq
  obtain ⟨secret,role⟩ := expandFields (expandFields k).1
  refine ⟨secret,?_,(List.cons.inj (Fields.args rfl h)).1⟩
  cases s <;> cases t <;> first | rfl | contradiction

theorem disjoint {x : TheoryTerm} {σ : Sub} {c h m}
    (skip : other x = true) (eq : enc σ x = content c h m) : False := by
  simp only [other,Bool.or_eq_true,beq_iff_eq] at skip
  rcases skip with binder | post
  · conv at eq => lhs; rw [binder]
    rw [Transcript.encPair,encoded] at eq
    exact (by decide : "0" ≠ "fin") (expandFields (Transcript.parts eq).1).2
  · conv at eq => lhs; rw [post]
    rw [Transcript.encPair,encoded,encoded] at eq
    have name := (expandFields (expandFields (Transcript.parts eq).1).1).2
    exact (by cases c <;> decide : "fin_keychts" ≠ label c) name

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

def Sent (T : Theory) (ex : Exe) (t : Rat) (c : Bool) (h m : Q) :=
  ∃ j r σ p z, tick j < t ∧ Fired T ex j r σ ∧ p ∈ r.premises ∧ honest r z p = true ∧
    Exchange.client p.name = c ∧ enc σ (arg p 19) = h ∧ enc σ (message z) = m

include layout valid

theorem origin {t c h m} (prev : Knowledge.Origin T ex t "hmac" [content c h m])
    (hidden : ¬ Knowledge.Uses T ex t h) : Sent T ex t c h m := by
  obtain ⟨⟨r,s⟩,mem,σ,j,lt,fire,bad⟩ := prev
  have member : r ∈ allRules T := by
    obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,a⟩ := List.mem_flatMap.mp rest
    obtain ⟨_,_,eq⟩ := List.mem_map.mp a
    exact (Prod.mk.inj eq).1 ▸ hu
  have test := List.all_eq_true.mp layout.sites _ mem
  have lk := layout.conditions.traffic.secrets.cert.complete.handshake.inputs
  cases s with
  | «variable» z =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨name,rfl⟩ := test
    have only : r ∈ (allRules T).filter (·.name == "Reveal_PSK") :=
      List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
    rw [layout.release] at only
    obtain rfl := List.mem_singleton.mp only
    have invalid := Inputs.release lk valid (s := "hmac") (.inr (.inr rfl)) fire bad
    exact False.elim ((by decide : "hmac" ≠ "Expand") invalid.1)
  | application xs =>
    change value (visible "hmac") (Knowledge.pick [content c h m]) σ (.application xs) ≠ Exposure.clear at bad
    have eq := Inputs.hit bad
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | cons => contradiction
      | nil =>
        have same : enc σ x = content c h m := (List.cons.inj eq).1
        simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at test
        rcases test with (⟨name,rfl⟩ | skip) | ⟨p,hp,form⟩
        · have only : r ∈ (allRules T).filter (·.name == "App_hmac") :=
            List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
          rw [layout.app] at only
          obtain rfl := List.mem_singleton.mp only
          have used : Knowledge.Uses T ex t (content c h m) := by
            rw [← same]
            exact ⟨j,rules[68],σ,_,Std.le_of_lt lt,fire,List.getElem_mem (n := 0) (by decide),rfl⟩
          have fk := Traffic.input lk valid (label := "fin") (by decide)
            (key := Traffic.expand h (label c) (Fields.app "h" [m])) (m := lit "0")
            (.inr ⟨_,used⟩)
          exact False.elim (hidden (Traffic.input lk valid (label := label c)
            (by cases c <;> decide) (.inl fk)))
        · exact (disjoint skip same).elim
        · refine ⟨j,r,σ,p,x,lt,fire,hp,form,?_⟩
          have shape := form
          simp only [honest,Bool.and_eq_true,beq_iff_eq] at shape
          have rawEq := shape.1.1.2
          conv at same => lhs; rw [rawEq]
          rw [data] at same
          obtain ⟨secret,role,msg⟩ := injective same
          exact ⟨role,secret,msg⟩

#tamarin_check_axioms origin
end TLS13Draft21.FinishedMAC
