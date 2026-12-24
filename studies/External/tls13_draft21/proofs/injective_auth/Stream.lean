import External.tls13_draft21.proofs.injective_auth.ClientAgreement

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Stream
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg field join)
open FinishedMAC (digestOf)
open Session (index rawKey)
open Derivation (Has)

def later (s : String) := s == "L_State_C4" || s == "L_State_S4"
def watch (s : String) := later s || s == "SendStream"
def serverKey (p : Fact TheoryTerm) (m : TheoryTerm) :=
  rawKey (FinishedMAC.derive (arg p 20) "serverats" (digestOf m))
def first (p f a : Fact TheoryTerm) :=
  p.name == "F_State_S2d" && f.name == "SendStream" && arg f 0 == arg p 0 &&
    arg f 4 == serverKey p (arg a 3) &&
    a == ⟨"RTranscript",false,[arg p 0,arg p 1,.pub "server",arg a 3]⟩
def check (r : Rule) (f : Fact TheoryTerm) :=
  !watch f.name || r.actions.any (fun a =>
    a == ⟨"SessionKey",false,[arg f 0,arg a 1,arg a 2,arg a 3,arg a 4]⟩) ||
  r.premises.any (fun p => later p.name && arg p 0 == arg f 0) ||
  (f.name == "SendStream" && r.premises.contains f) ||
  r.premises.any (fun p => r.actions.any (first p f))
def checked (r : Rule) := r.conclusions.all (check r)
def output (ep : Rule × Fact TheoryTerm) :=
  let a := ep.2
  let send := component (arg a 4) 0
  ep.1.premises.any fun p =>
    let c := Exchange.client p.name
    Session.atKeys p.name && Transcript.stages p.name && Tickets.keyed p.name &&
    Transcript.role p.name == side c &&
    a.args == [arg p 0,arg p 1,arg p 2,arg a 3,Signed.ttPair send (rawKey (arg p (index c)))] &&
    (send == rawKey (arg p (index (!c))) ||
      (!c && ep.1.premises.any (fun s => s.name == "SendStream" &&
        arg s 0 == arg p 0 && arg s 4 == send)))

structure Layout (T : Theory) : Prop where
  keys : KeyPair.Checked T output
  flow : (allRules T).all checked = true
  once : (allRules T).all (IndexedBudget.balanced Session.states [("SessionKey",0)]) = true

def Passed (ex : Exe) (t : Rat) (id : Q) :=
  ∃ j a b s k, j < t ∧ ex.trace.actionOccursAt (row "SessionKey" [id,a,b,s,k]) j
def Original (ex : Exe) (id key : Q) :=
  ∃ a h m j, Has ex.trace id a (lit "server") h ∧
    ex.trace.actionOccursAt (row "RTranscript" [id,a,lit "server",m]) j ∧
    key = Traffic.receive true h m
def Before (ex : Exe) (t : Rat) (f : G) :=
  watch f.name = true → Passed ex t (field f 0) ∨
    (f.name = "SendStream" ∧ Original ex (field f 0) (field f 4))

theorem raw (σ : Sub) (z : TheoryTerm) : enc σ (rawKey z) =
    Traffic.expand (enc σ z) "adke_wk" (lit "0") := by
  simp only [rawKey,Traffic.expand,enc,Term.inst_app,Term.inst_pub,Fields.applied,List.map_cons,
    List.map_nil,Fields.app,join,lit,Transcript.lit]
  rfl

private theorem advance {ex i j id} (lt : i < j) (h : Passed ex (tick i) id) :
    Passed ex (tick j) id := by
  obtain ⟨t,a,b,s,k,le,seen⟩ := h
  exact ⟨t,a,b,s,k,Std.lt_trans le (Tickets.earlier lt),seen⟩

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

include layout valid

theorem before {j r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Before ex (tick j) (p.inst E σ) := by
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,made,same⟩ := fire.origin valid p hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    rw [← same]
    simp only [Before,Transcript.atField,show (f.inst E τ).name = f.name from rfl]
    intro on
    have chk := List.all_eq_true.mp (List.all_eq_true.mp layout.flow q hq) f (List.mem_filter.mp hf).1
    simp only [check,on,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true,
      Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at chk
    rcases chk with ((⟨a,ha,shape⟩ | ⟨x,hx,stage,tid⟩) | ⟨_,copy⟩) | ⟨x,hx,a,ha,initial⟩
    · have act := (made.firingAt valid).action a ha
      rw [shape] at act
      exact .inl ⟨_,enc τ (arg a 1),enc τ (arg a 2),enc τ (arg a 3),enc τ (arg a 4),
        Tickets.earlier lt,act⟩
    · have h := ih i lt made x hx (show watch x.name = true by simp [watch,stage])
      have no : x.name ≠ "SendStream" := by
        intro eq
        rw [eq] at stage
        contradiction
      simp only [Transcript.atField,tid,show (x.inst E τ).name = x.name from rfl,no,
        false_and,or_false] at h
      exact .inl (advance lt h)
    · have h := ih i lt made f copy on
      simp only [Transcript.atField,show (f.inst E τ).name = f.name from rfl] at h
      exact h.imp_left (advance lt)
    · simp only [first,Bool.and_eq_true,beq_iff_eq] at initial
      obtain ⟨⟨⟨⟨name,stream⟩,tid⟩,key⟩,form⟩ := initial
      have act := (made.firingAt valid).action a ha
      rw [form] at act
      let ctx := layout.keys.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete
      obtain ⟨_,master,rhs⟩ := Derivation.chain valid ctx.handshake.kdf made x hx (by rw [name]; rfl)
      rw [name] at rhs
      rw [tid,key]
      refine .inr ⟨stream,_,_,enc τ (arg a 3),_,rhs,act,?_⟩
      unfold serverKey
      rw [raw,FinishedMAC.encoded,master]
      have digest : enc τ (digestOf (arg a 3)) = Fields.app "h" [enc τ (arg a 3)] :=
        Fields.applied "h" [(arg a 3).inst τ]
      rw [digest]
      rfl

#tamarin_check_axioms before
end TLS13Draft21.Stream
