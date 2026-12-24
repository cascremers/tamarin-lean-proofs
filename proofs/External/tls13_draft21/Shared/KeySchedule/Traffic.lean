import External.tls13_draft21.Shared.Secrecy.HandshakeSecret
import External.tls13_draft21.Shared.KeySchedule.Session

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Traffic
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field join)
open Signed (ttPair)
open Session (index tag atKeys)
open Knowledge (Uses Access)

noncomputable def expand (key : Q) (label : String) (m : Q) :=
  Fields.app "Expand" [key,join (lit label) m,lit "32"]
noncomputable def ats (c : Bool) (master m : Q) :=
  expand master (tag c) (Fields.app "h" [m])
noncomputable def receive (c : Bool) (h m : Q) :=
  expand (ats c (Derivation.ms h) m) "adke_wk" (lit "0")

theorem input {T : Theory} {ex : Exe} (layout : Inputs.Layout T) (valid : Valid T ex)
    {t key m label} (ne : label ≠ "rms") (known : Access T ex t (expand key label m)) :
    Uses T ex t key := by
  rcases Inputs.expand layout valid known with ⟨_,lt,used⟩ | ⟨_,_,eq⟩
  · exact PairSecret.raise lt used
  · exact False.elim (different ne (Transcript.parts eq).1)

def key (p : Fact TheoryTerm) :=
  let c := Exchange.client p.name
  arg p (index c) == .app "Expand" [arg p 20,ttPair (.pub (tag c)) (.app "h" [arg p 4]),.pub "32"]
def identity (p : Fact TheoryTerm) (s : TheoryTerm) : Fact TheoryTerm :=
  ⟨"CIdentity",false,[arg p 0,arg p 1,.pub (side (Exchange.client p.name)),ttPair (arg p 2) s]⟩
def check (r : Rule) (f : Fact TheoryTerm) :=
  !atKeys f.name || (key f &&
    (!Exchange.client f.name || (r.actions.contains (identity f (arg f 25)) &&
    (arg f 25 == Identity.fixed || r.actions.contains ⟨"Neq",false,[arg f 15,.pub "na"]⟩))))
def checked (r : Rule) := r.conclusions.all (check r)
def session (ep : Rule × Fact TheoryTerm) :=
  let a := ep.2
  let r := ep.1
  let s := arg a 3
  r.premises.any fun p =>
    let c := Exchange.client p.name
    atKeys p.name && Flight.mature p.name && Tickets.keyed p.name &&
    a.args == [arg p 0,arg p 1,arg p 2,s,ttPair (component (arg a 4) 0)
      (Session.rawKey (arg p (index c)))] &&
    r.actions.contains ⟨"RMode",false,[arg p 0,arg p 1,.pub (side c),arg p 15]⟩ &&
    (if c then s == arg p 25 || arg p 15 == .pub "na" else r.actions.contains (identity p s))

structure Layout (T : Theory) : Prop where
  secrets : Certificates.Layout T
  lookup : (theory T).emitters "K" = [(rules[54],rules[54].actions[0])]
  sessionKeys : ((theory T).emitters "SessionKey").all session = true
  states : (allRules T).all checked = true
  modes : one T "RMode" = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace)

def commit (ex : Exe) (t : Rat) (id a who b status : Q) :=
  ex.trace.actionOccursAt (row "CIdentity" [id,a,who,join b status]) t
def Data (ex : Exe) (t : Rat) (p : G) :=
  let c := Exchange.client p.name
  field p (index c) = ats c (field p 20) (field p 4) ∧
  (c = true → (∃ u, u < t ∧ commit ex u (field p 0) (field p 1) (lit (side c)) (field p 2) (field p 25)) ∧
    (field p 15 = lit "na" → field p 25 = join (lit "0") (lit "auth")))

theorem identityAt {t σ p s} (h : ex.trace.actionOccursAt ((identity p s).inst E σ) t) :
    commit ex t (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (side (Exchange.client p.name)))
      (enc σ (arg p 2)) (enc σ s) := by
  rw [commit,← Transcript.make]
  exact h

include layout valid

theorem used {t key} (seen : ex.trace.actionOccursAt (row "K" [key]) t) : Uses T ex t key := by
  obtain ⟨ep,mem,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  change ep ∈ (theory T).emitters "K" at mem
  rw [layout.lookup] at mem
  obtain rfl := List.mem_singleton.mp mem
  have same : cls (v σ "x") = key := Option.some.inj (col eq 0)
  rw [← same]
  exact ⟨i,rules[54],σ,_,Std.le_refl _,fire,List.getElem_mem (n := 0) (by decide),rfl⟩

theorem fromKey {t c h m} (known : Uses T ex t (receive c h m)) : Uses T ex t h := by
  have lk := layout.secrets.cert.complete.handshake.inputs
  have first := input lk valid (label := "adke_wk") (by decide) (.inl known)
  have second := input lk valid (label := tag c) (by cases c <;> decide) (.inl first)
  obtain ⟨u,lt,_,result⟩ := Inputs.extract lk valid (.inl second)
  exact PairSecret.raise lt result

include neq

theorem data {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (stage : atKeys p.name = true) : Data ex (tick i) (p.inst E σ) := by
  obtain ⟨ep,he,τ,j,lt,here,same⟩ := fire.origin valid p mem
  obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
  have name := congrArg Fact.name same
  change f.name = p.name at name
  have h := List.all_eq_true.mp (List.all_eq_true.mp layout.states _ hq) _ (List.mem_filter.mp hf).1
  have active := name.symm ▸ stage
  simp only [check,show atKeys f.name = true from active,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,key,Bool.not_eq_true',beq_iff_eq,List.contains_iff_mem] at h
  rw [← same]
  simp only [Data,Transcript.atField,show (f.inst E τ).name = f.name from rfl]
  constructor
  · rw [h.1]
    simp only [ats,expand,ttPair,enc,Term.inst_app,Term.inst_pub,Fields.applied,List.map_cons,List.map_nil,
      Fields.app,join,lit,Transcript.lit]
    rfl
  intro client
  obtain ⟨seen,why⟩ := h.2.resolve_left (by simp [client])
  refine ⟨⟨_,Tickets.earlier lt,identityAt ((here.firingAt valid).action _ seen)⟩,?_⟩
  intro na
  rcases why with fixed | guard
  · rw [fixed]
    exact Transcript.make ..
  have act := (here.firingAt valid).action _ guard
  change ex.trace.actionOccursAt (row "Neq" [enc τ (arg f 15),lit "na"]) _ at act
  rw [na] at act
  exact False.elim (neq _ act)

#tamarin_check_axioms fromKey
#tamarin_check_axioms data
end TLS13Draft21.Traffic
