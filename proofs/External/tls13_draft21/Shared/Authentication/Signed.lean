import External.tls13_draft21.Shared.Authentication.Credentials

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Signed
open Tamarin.Semantics Marks Credentials
open Transcript (arg enc Chain Recorded Tr)
abbrev ttPair (x y : TheoryTerm) : TheoryTerm := .app "pair" [x,y]
abbrev cv (s : String) := if s == "client" then "client_cv" else "server_cv"
abbrev cert (s : String) (m rest : TheoryTerm) :=
  ttPair (.pub (cv s)) (.app "h" [ttPair m rest])
noncomputable def signed (s : String) (m rest : Q) :=
  Transcript.join (lit (cv s)) (Fields.app "h" [Transcript.join m rest])

theorem ground (s : String) (m rest : TheoryTerm) (σ : Sub) :
    enc σ (cert s m rest) = signed s (enc σ m) (enc σ rest) := by
  rw [show cert s m rest = .app "pair" [_,_] from rfl, Transcript.encPair]
  unfold signed
  apply congrArg (Transcript.join (lit (cv s)))
  exact (Fields.applied "h" [(ttPair m rest).inst σ]).trans
    (congrArg (fun q => Fields.app "h" [q]) (Transcript.encPair σ m rest))

theorem split {s t : String} {m n x y : Q}
    (hs : s = "client" ∨ s = "server") (ht : t = "client" ∨ t = "server")
    (same : signed s m x = signed t n y) : s = t ∧ m = n := by
  have pairEq := Transcript.parts same
  have inner := (List.cons.inj (Fields.args rfl pairEq.2)).1
  refine ⟨?_,(Transcript.parts inner).1⟩
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> try rfl
  · exact False.elim (different (a := "client_cv") (b := "server_cv") (by decide +kernel) pairEq.1)
  · exact False.elim (different (a := "server_cv") (b := "client_cv") (by decide +kernel) pairEq.1)

def signing (r : Rule) (m k : TheoryTerm) : Bool :=
  r.premises.any fun p =>
    Transcript.stages p.name &&
    r.premises.contains ⟨"Ltk",true,[arg p 1,k]⟩ &&
    m == cert (Transcript.role p.name) (arg p 4)
      (component (component (component m 1) 0) 1)

def checkSite (ep : Rule × SignatureOccurrence.Site) : Bool :=
  match ep.2 with
  | .signature m k =>
    (ep.1.name == "App_sign" && m == .var ⟨"x1",.msg⟩ && k == .var ⟨"x2",.msg⟩) || signing ep.1 m k
  | _ => false

def traces (r : Rule) := (r.conclusions ++ r.actions).all (Transcript.stateCheck r)

structure Layout (T : Theory) : Prop extends Credentials.Layout T where
  signingRule : (allRules T).filter (·.name == "App_sign") = [rules[74]]
  sites : (SignatureOccurrence.obligations (allRules T)).all checkSite = true
  transcript : (allRules T).all traces = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

def Origin (tr : Tr) (actor : Q) (s : String) (m : Q) :=
  ∃ tid nc ns, Chain nc ns m ∧ Recorded tr tid actor (lit s) nc ns

include layout valid

theorem state {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (stage : Transcript.stages p.name = true) :
    Chain (enc σ (arg p 5)) (enc σ (arg p 6)) (enc σ (arg p 4)) ∧
      Recorded ex.trace (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (Transcript.role p.name))
        (enc σ (arg p 5)) (enc σ (arg p 6)) := by
  have h := Execution.Fired.premise_invariant (T := theory T) valid (Transcript.Good ex.trace) (by
    intro j q τ fired mem pre f hf
    exact Transcript.toState pre (fun b hb => ⟨_,(fired.firingAt valid).action b hb⟩)
      (List.all_eq_true.mp (List.all_eq_true.mp layout.transcript q mem) f hf)) fire p hp
  have data := h.2 stage
  simp only [Transcript.atField] at data
  exact data

theorem honest {i r σ} (fire : Fired T ex i r σ) {key : M} {owner : Q}
    {j τ} (reg : Fired T ex j R[0] τ) (who : cls (pub τ "A") = owner)
    (registered : cls (fresh τ "ltkA") = cls key)
    {s : String} (side : s = "client" ∨ s = "server")
    {m k : TheoryTerm} (check : signing r m k = true) {message rest : Q}
    (same : enc σ m = signed s message rest)
    (keyEq : enc σ k = cls key) : Origin ex.trace owner s message := by
  simp only [signing,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at check
  obtain ⟨p,hp,⟨stage,priv⟩,form⟩ := check
  rw [form,ground] at same
  have isRole : Transcript.role p.name = "client" ∨ Transcript.role p.name = "server" := by
    unfold Transcript.role
    split <;> simp
  obtain ⟨role,transcript⟩ := split isRole side same
  obtain ⟨ρ,l,made,actor,ltk⟩ := privateKey layout.toLayout valid fire _ priv rfl
    (owner := enc σ (arg p 1)) (key := enc σ k) rfl rfl
  have actorEq := actor.symm.trans ((sameOwner layout.toLayout valid made reg
    (ltk.trans (keyEq.trans registered.symm))).trans who)
  obtain ⟨chain,record⟩ := state layout valid fire p hp stage
  rw [← actorEq,← role,← transcript]
  exact ⟨_,_,_,chain,record⟩

omit layout valid in
private theorem siteMember {r site}
    (mem : (r,site) ∈ SignatureOccurrence.obligations (allRules T)) : r ∈ allRules T := by
  obtain ⟨q,hq,cases⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp cases
  obtain ⟨_,_,b⟩ := List.mem_flatMap.mp a
  obtain ⟨_,_,h⟩ := List.mem_map.mp b
  exact (Prod.mk.inj h).1 ▸ hq

open SignatureOccurrence in
theorem signingSite {i r σ} (fire : Fired T ex i r σ) {key : M} {owner : Q}
    {j τ} (reg : Fired T ex j R[0] τ) (who : cls (pub τ "A") = owner)
    (registered : cls (fresh τ "ltkA") = cls key)
    (clean : ¬ Revealed ex owner (tick i))
    {data : M}
    (x : Var) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (arg : TheoryTerm) (ha : arg ∈ p.args)
    (visible : .variable x ∈ (encode arg).fields)
    (checked : cls (.app "verify" [σ x,data,pk key]) = cls (.app "true" [])) :
    ∃ l rule κ m k, l < i ∧ Fired T ex l rule κ ∧
      (rule,Site.signature m k) ∈ SignatureOccurrence.obligations (allRules T) ∧
      signing rule m k = true ∧ enc κ m = cls data ∧ enc κ k = cls key := by
  classical
  let guard := exactPair (cls data) (cls (pk key))
  let mark := byPublicKey guard
  have observed := verified guard (σ x) data (pk key) checked (by simp [guard,exactPair])
  have dirty : ¬ Clean mark (signatures mark) (p.inst E σ) := by
    intro good
    have none := visible_clear (signatures mark) σ ha visible good
    exact Bool.noConfusion ((congrFun none []).symm.trans observed)
  obtain ⟨⟨rule,site⟩,mem,κ,l,lt,fired,hit⟩ := earlierIn (T := theory T) mark (signatures mark)
    valid fire p hp dirty
  have allowed := List.all_eq_true.mp layout.sites _ mem
  cases site with
  | «variable» | token => contradiction
  | signature m k =>
    have eq : enc κ m = cls data ∧ cls (pk (k.inst κ)) = cls (pk key) := by
      by_cases good : enc κ m = cls data ∧ MsgE.applySym "pk" [enc κ k] = cls (pk key)
      · exact ⟨good.1,(Msg.cls_app ..).trans good.2⟩
      apply False.elim
      apply hit
      funext path
      change decide (enc κ m = cls data ∧ MsgE.applySym "pk" [enc κ k] = cls (pk key)) = false
      exact decide_eq_false good
    have same := samePk eq.2
    simp only [checkSite,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨⟨name,rfl⟩,rfl⟩ | legit
    · have h : rule ∈ (allRules T).filter (·.name == "App_sign") :=
        List.mem_filter.mpr ⟨siteMember mem,beq_iff_eq.mpr name⟩
      rw [layout.signingRule] at h
      obtain rfl := List.mem_singleton.mp h
      exact (hidden layout.toLayout valid reg fired (fun ⟨t,rev,le⟩ => clean ⟨t,who ▸ rev,
        Std.lt_trans le (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt))⟩) (same.trans registered.symm)).elim
    · exact ⟨l,rule,κ,m,k,lt,fired,mem,legit,eq.1,same⟩

open SignatureOccurrence in
theorem origin {i r σ} (fire : Fired T ex i r σ) {key : M} {owner : Q}
    {j τ} (reg : Fired T ex j R[0] τ) (who : cls (pub τ "A") = owner)
    (registered : cls (fresh τ "ltkA") = cls key)
    (clean : ¬ Revealed ex owner (tick i))
    {s : String} (side : s = "client" ∨ s = "server")
    {message rest : Q} {data : M} (form : cls data = signed s message rest)
    (x : Var) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (arg : TheoryTerm) (ha : arg ∈ p.args)
    (visible : .variable x ∈ (encode arg).fields)
    (checked : cls (.app "verify" [σ x,data,pk key]) = cls (.app "true" [])) :
    Origin ex.trace owner s message := by
  obtain ⟨_,_,_,_,_,_,fired,_,legit,eq,same⟩ := signingSite layout valid fire reg who
    registered clean x p hp arg ha visible checked
  exact honest layout valid fired reg who registered side legit (eq.trans form) same

#tamarin_check_axioms signingSite
#tamarin_check_axioms origin
end TLS13Draft21.Signed
