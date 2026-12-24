import External.tls13_draft21.Shared.Authentication.Witness

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Anchor
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join field)
open Signed (ttPair)
open Flight (Bound)

def Presented (ex : Exe) (id a who b transcript : Q) (t : Rat) :=
  ∃ x, ex.trace.actionOccursAt (row "CIdentity" [id,a,who,join b (join x (lit "auth"))]) t ∧
    ex.trace.actionOccursAt (row "CTranscript" [id,a,who,transcript]) t
def Linked (T : Theory) (ex : Exe) (i : Rat) (id a who b mode : Q) :=
  ∃ (c : Bool), ∃ k m t, who = lit (side c) ∧ t ≤ i ∧
    Bound T ex i c id a k m mode ∧ Presented ex id a who b m t

def commit (p : Fact TheoryTerm) (m : TheoryTerm) : Fact TheoryTerm :=
  ⟨"CTranscript",false,[arg p 0,arg p 1,.pub (side (Exchange.client p.name)),m]⟩
def client (r : Rule) (f : Fact TheoryTerm) :=
  f.name != "F_State_C3" ||
    (r.actions.contains (Traffic.identity f (arg f 25)) && r.actions.contains (commit f (arg f 4)) &&
      (arg f 25 == Identity.fixed || r.actions.contains ⟨"Neq",false,[arg f 15,.pub "na"]⟩))
def checked (r : Rule) := r.conclusions.all (client r)
def finishes (r : Rule) (a p : Fact TheoryTerm) :=
  let c := Exchange.client p.name
  let s := arg a 3
  Flight.mature p.name &&
  a.args == [arg p 0,arg p 1,arg p 2,s,arg a 4] &&
  r.actions.contains ⟨"RMode",false,[arg p 0,arg p 1,.pub (side c),arg p 15]⟩ &&
  ((p.name == "F_State_C3" && (s == arg p 25 || arg p 15 == .pub "na")) ||
    (r.actions.contains (Traffic.identity p s) &&
      r.actions.any (fun f => f == commit p (arg f 3) && Transcript.step (arg p 4) 3 (arg f 3))))
def session (ep : Rule × Fact TheoryTerm) := ep.1.premises.any (finishes ep.1 ep.2)

structure Layout (T : Theory) : Prop where
  witnesses : Witness.Layout T
  clients : (allRules T).all checked = true
  sessions : ((theory T).emitters "SessionKey").all session = true

def ClientState (ex : Exe) (t : Rat) (p : G) :=
  (∃ x, field p 25 = join x (lit "auth")) ∨ field p 15 = lit "na" →
    ∃ j, j < t ∧ Presented ex (field p 0) (field p 1) (lit (side (Exchange.client p.name)))
      (field p 2) (field p 4) j

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace)

include layout valid neq

theorem fromClient {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (isClient : p.name = "F_State_C3") : ClientState ex (tick i) (p.inst E σ) := by
  obtain ⟨ep,he,τ,j,lt,here,same⟩ := fire.origin valid p hp
  obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
  have name := congrArg Fact.name same
  change f.name = p.name at name
  have h := List.all_eq_true.mp (List.all_eq_true.mp layout.clients _ hq) _ (List.mem_filter.mp hf).1
  simp only [client,name.trans isClient,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rw [← same]
  simp only [ClientState,Transcript.atField,show (f.inst E τ).name = f.name from rfl]
  intro auth
  have status : ∃ x, enc τ (arg f 25) = join x (lit "auth") := by
    rcases auth with yes | mode
    · exact yes
    rcases h.2 with fixed | guard
    · rw [fixed]
      exact ⟨_,Transcript.make (.pub "0".toUTF8) (.pub "auth".toUTF8)⟩
    have act := (here.firingAt valid).action _ guard
    change ex.trace.actionOccursAt (row "Neq" [enc τ (arg f 15),lit "na"]) _ at act
    rw [mode] at act
    exact False.elim (neq _ act)
  obtain ⟨x,eq⟩ := status
  have id := Traffic.identityAt ((here.firingAt valid).action _ h.1.1)
  rw [Traffic.commit,eq] at id
  exact ⟨tick j,Tickets.earlier lt,x,id,(here.firingAt valid).action _ h.1.2⟩

theorem linked {id a b pas keys i role mode}
    (seen : ex.trace.actionOccursAt (row "SessionKey" [id,a,b,join pas (lit "auth"),keys]) i)
    (negotiated : ex.trace.actionOccursAt (row "RMode" [id,a,role,mode]) i) :
    Linked T ex i id a role b mode := by
  obtain ⟨ep,mem,σ,j,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have h := List.all_eq_true.mp layout.sessions _ mem
  simp only [session,finishes,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨p,hp,⟨⟨stage,args⟩,modeSeen⟩,why⟩ := h
  have cols : ep.2.args.map (enc σ) = [id,a,b,join pas (lit "auth"),keys] := congrArg Fact.args eq
  rw [args] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,rfl,status,_⟩ := cols
  have ctx := layout.witnesses.agreement.messages.conditions.traffic
  have bound := Flight.held.mp (Flight.atState ctx.secrets.cert.complete.handshake valid fire p hp) stage
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have same := Theory.sameTimeAction (T := theory T) tr "RMode" ctx.modes rfl rfl negotiated
    ((fire.firingAt valid).action _ modeSeen)
  have roleEq : role = lit (side (Exchange.client p.name)) := Option.some.inj (col same 2)
  have modeEq : mode = enc σ (arg p 15) := Option.some.inj (col same 3)
  subst role mode
  rcases why with ⟨isClient,reason⟩ | ⟨idEvent,f,hf,form,step⟩
  · have state := fromClient layout valid neq fire p hp isClient
    simp only [ClientState,Transcript.atField,show (p.inst E σ).name = p.name from rfl] at state
    have yes : (∃ x, enc σ (arg p 25) = join x (lit "auth")) ∨ enc σ (arg p 15) = lit "na" := by
      rcases reason with copy | fixed
      · rw [copy] at status
        exact .inl ⟨_,status⟩
      · exact .inr (congrArg (enc σ) fixed)
    obtain ⟨u,lt,commit⟩ := state yes
    exact ⟨_,_,_,u,rfl,Std.le_of_lt lt,bound,commit⟩
  · have id := Traffic.identityAt ((fire.firingAt valid).action _ idEvent)
    rw [Traffic.commit,status] at id
    have transcript := (fire.firingAt valid).action _ hf
    rw [form] at transcript
    exact ⟨_,_,_,_,rfl,Std.le_refl _,Flight.extend bound step,pas,id,transcript⟩

#tamarin_check_axioms fromClient
#tamarin_check_axioms linked
end TLS13Draft21.Anchor
