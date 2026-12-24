import External.tls13_draft21.Shared.Authentication.Anchor

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.KeyPair
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field join)
open Signed (ttPair)
open Session (index tag atKeys)

def hasKey (f : Fact TheoryTerm) (c : Bool) :=
  arg f (index c) == .app "Expand" [arg f 20,ttPair (.pub (tag c)) (.app "h" [arg f 4]),.pub "32"]

def checked (r : Rule) := r.conclusions.all fun f =>
  !atKeys f.name || (hasKey f true && hasKey f false &&
    (Exchange.client f.name || r.actions.contains
      ⟨"RTranscript",false,[arg f 0,arg f 1,.pub "server",arg f 4]⟩))

def session (ep : Rule × Fact TheoryTerm) :=
  let a := ep.2
  ep.1.premises.any fun p =>
    let c := Exchange.client p.name
    atKeys p.name && Transcript.stages p.name && Tickets.keyed p.name &&
    Transcript.role p.name == side c &&
    a.args == [arg p 0,arg p 1,arg p 2,arg a 3,
      ttPair (Session.rawKey (arg p (index (!c)))) (Session.rawKey (arg p (index c)))] &&
    (!c || (p.name == "F_State_C3" && (arg a 3 == arg p 25 || arg p 15 == .pub "na")))

def beforeSend : IndexedBudget.Fields :=
  (pathStates true).filter (fun f => f.1 != "F_State_S3")

structure Checked (T : Theory) (output : Rule × Fact TheoryTerm → Bool) : Prop where
  anchors : Anchor.Layout T
  projections : (allRules T).all checked = true
  outputs : ((theory T).emitters "SessionKey").all output = true
  unique : (allRules T).all (IndexedBudget.balanced beforeSend [("RTranscript",0)]) = true
  singles : one T "RTranscript" = true

abbrev Layout (T : Theory) := Checked T session

def Data (ex : Exe) (p : G) :=
  (∀ c, field p (index c) = Traffic.ats c (field p 20) (field p 4)) ∧
  (Exchange.client p.name = false → ∃ j, ex.trace.actionOccursAt
    (row "RTranscript" [field p 0,field p 1,lit "server",field p 4]) j)

variable {T : Theory} {ex : Exe} {output : Rule × Fact TheoryTerm → Bool}
    (layout : Checked T output) (valid : Valid T ex)

private theorem projected {f : Fact TheoryTerm} {c : Bool} (h : hasKey f c = true) (σ : Sub) :
    enc σ (arg f (index c)) = Traffic.ats c (enc σ (arg f 20)) (enc σ (arg f 4)) := by
  simp only [hasKey,beq_iff_eq] at h
  rw [h]
  simp only [Traffic.ats,Traffic.expand,ttPair,enc,Term.inst_app,Term.inst_pub,Fields.applied,
    List.map_cons,List.map_nil,Fields.app,join,lit,Transcript.lit]
  rfl

include layout valid

theorem data {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (stage : atKeys p.name = true) : Data ex (p.inst E σ) := by
  obtain ⟨ep,he,τ,j,_,here,same⟩ := fire.origin valid p mem
  obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
  have name := congrArg Fact.name same
  change f.name = p.name at name
  have h := List.all_eq_true.mp (List.all_eq_true.mp layout.projections _ hq) _ (List.mem_filter.mp hf).1
  simp only [show atKeys f.name = true by rw [name,stage],Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,List.contains_iff_mem] at h
  rw [← same]
  simp only [Data,Transcript.atField,show (f.inst E τ).name = f.name from rfl]
  refine ⟨?_,?_⟩
  · intro c
    cases c
    · exact projected h.1.2 τ
    · exact projected h.1.1 τ
  · intro role
    exact ⟨_,(here.firingAt valid).action _ (h.2.resolve_left (by simp [role]))⟩

#tamarin_check_axioms data
end TLS13Draft21.KeyPair
