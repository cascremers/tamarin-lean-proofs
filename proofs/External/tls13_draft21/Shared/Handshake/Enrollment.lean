import External.tls13_draft21.Shared.Secrecy.External

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Enrollment
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field)
open Tickets (keyStore entry)

def Source (T : Theory) (ex : Exe) (t : Rat) (c : Bool) (a k : Q) :=
  External.Assigned T ex c a k ∨ ∃ b s, Tickets.Prior ex.trace t ⟨a,b,lit (side c),k,s⟩

theorem shift {T ex t u c a k} (lt : t < u) (src : Source T ex t c a k) : Source T ex u c a k := by
  rcases src with h | ⟨b,s,id,h,m,r,seen,before⟩
  · exact .inl h
  · exact .inr ⟨b,s,id,h,m,r,seen,Std.lt_trans before lt⟩

def client (s : String) := Tickets.side s == "client"
def active (s : String) := keyStore s || Transcript.start s || Tickets.middle s
def mode (p : Fact TheoryTerm) := if keyStore p.name then .pub "1" else arg p 15
def enabled (p : Fact TheoryTerm) :=
  mode p == .pub "1" || mode p == Signed.ttPair (.pub "0") (.pub "1")
def copy (p f : Fact TheoryTerm) :=
  active p.name && enabled p && client p.name == client f.name &&
  (entry p).actor == (entry f).actor && (entry p).key == (entry f).key
def issued (f a : Fact TheoryTerm) :=
  Tickets.ticket (entry f) a && (entry f).role == .pub (side (client f.name))
def check (r : Rule) (f : Fact TheoryTerm) :=
  !active f.name || mode f == .pub "na" || r.name == "out_of_band_psk" ||
  r.actions.any (issued f) || r.premises.any (fun p => copy p f)
def checked (r : Rule) := r.conclusions.all (check r)
def Good (T : Theory) (ex : Exe) (t : Rat) (p : G) :=
  active p.name = true → (if keyStore p.name then lit "1" else field p 15) ≠ lit "na" →
    Source T ex t (client p.name) (Tickets.read p).actor (Tickets.read p).key

private theorem enabledMode {p} (σ : Sub) (h : enabled p = true) : enc σ (mode p) ≠ lit "na" := by
  simp only [enabled,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with eq | eq <;> rw [eq]
  · exact different (a := "1") (b := "na") (by decide)
  · intro clash
    have no := congrArg (fun z => (Weights.view (fun _ => false) z []).2 2) clash
    exact Bool.noConfusion (show false = true from no)

variable {T : Theory} {ex : Exe} (valid : Valid T ex)
    (layout : External.Layout T) (flow : (allRules T).all checked = true)

theorem read {t} {σ : Sub} {p : Fact TheoryTerm} :
    Good T ex t (p.inst E σ) ↔ (active p.name = true → enc σ (mode p) ≠ lit "na" →
      Source T ex t (client p.name) (enc σ (entry p).actor) (enc σ (entry p).key)) := by
  simp only [Good,show (p.inst E σ).name = p.name from rfl,Transcript.atField,Tickets.read_inst,mode]
  cases h : keyStore p.name <;> rfl

include valid layout flow

theorem acquire {j r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    Good T ex (tick j) (p.inst E σ) := by
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,here,same⟩ := fire.origin valid p mem
    obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
    rw [← same,read]
    intro on nonzero
    have member := (List.mem_filter.mp hf).1
    have h := List.all_eq_true.mp (List.all_eq_true.mp flow q hq) _ member
    simp only [check,on,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
    rcases h with ((eq | name) | ⟨a,ma,ticket⟩) | ⟨x,mx,copied⟩
    · exact (nonzero (congrArg (enc τ) eq)).elim
    · have only : q ∈ (allRules T).filter (·.name == "out_of_band_psk") :=
        List.mem_filter.mpr ⟨hq,beq_iff_eq.mpr name⟩
      rw [layout.oob] at only
      obtain rfl := List.mem_singleton.mp only
      change f ∈ [R[38].conclusions[0],R[38].conclusions[1],R[38].conclusions[2],R[38].conclusions[3]] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact .inl ⟨i,τ,here,rfl,rfl⟩
      · exact .inl ⟨i,τ,here,rfl,rfl⟩
      all_goals contradiction
    · simp only [issued,Bool.and_eq_true,beq_iff_eq] at ticket
      have seen := (here.firingAt valid).action a ma
      let w := arg a 3
      let m := component (component (component (component w 1) 1) 1) 1
      refine .inr ⟨enc τ (entry f).peer,enc τ (entry f).status,enc τ (arg a 0),
        enc τ (component w 0),enc τ m,tick i,?_,Tickets.earlier lt⟩
      rw [beq_iff_eq.mp ticket.1] at seen
      simp only [ticket.2,Fact.inst,List.map_cons,List.map_nil,packed,Term.inst_app,Transcript.make] at seen
      exact seen
    · simp only [copy,Bool.and_eq_true,beq_iff_eq] at copied
      obtain ⟨⟨⟨⟨yes,en⟩,role⟩,actor⟩,key⟩ := copied
      have old := read.mp (ih i lt here x mx) yes (enabledMode τ en)
      rw [role,actor,key] at old
      exact shift (Tickets.earlier lt) old

#tamarin_check_axioms acquire
end TLS13Draft21.Enrollment
