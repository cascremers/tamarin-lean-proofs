import External.tls13_draft21.Shared.Handshake.Delivery

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Reception
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join Chain Recorded)
open Signed (ttPair)
open FinishedMAC (code complete content mac full checkIn)
open Knowledge (visible selected pick)
open Tamarin.Semantics.ConstructorOccurrence hiding Q

variable {T : Theory} {ex : Exe} (layout : FinishedMAC.Layout T) (valid : Valid T ex)
    (accept : Finished.Accepts ex.trace)

def Accepted (T : Theory) (ex : Exe) (t : Rat) (id a who : Q) :=
  ∃ (c : Bool), ∃ k m mode nc ns,
    who = lit (side c) ∧ Flight.Bound T ex t c id a k m mode ∧
    Knowledge.Origin T ex t "hmac" [content (!c) k m] ∧ Chain nc ns m ∧ Recorded ex.trace id a who nc ns ∧
    ex.trace.actionOccursAt (row "CTranscript" [id,a,who,complete (!c) k m]) t ∧
    ex.trace.actionOccursAt (row "CNonces" [id,a,who,join nc ns]) t

include valid in
private theorem observe {i r σ} (fire : Fired T ex i r σ) {c : Bool} {h m : Q} {z : Var}
    (eq : cls (σ z) = code c h m) {q : Fact TheoryTerm} (hq : q ∈ r.premises) {x}
    (hx : x ∈ Exposure.select selected q) (hit : Site.variable z ∈ (encode (visible "hmac") x).fields) :
    Knowledge.Origin T ex (tick i) "hmac" [content c h m] := by
  obtain ⟨msg,form⟩ := Quotient.exists_rep (content c h m)
  change cls msg = content c h m at form
  have same : cls (σ z) = cls (.app "hmac" [msg]) := by
    have app : cls (.app "hmac" [msg]) = Fields.app "hmac" [cls msg] := Fields.applied "hmac" [msg]
    rw [app,form]
    exact eq
  have respect := Knowledge.respects (s := "hmac") (.inr (.inr rfl)) (pick [content c h m])
  have dirty := dirtyVariable respect selected (σ := σ) (args := [msg]) hx hit same (by
    apply Knowledge.picked.mpr
    exact congrArg (fun z => [z]) form)
  obtain ⟨ep,mem,τ,j,lt,made,bad⟩ := ConstructorOccurrence.earlier (T := theory T)
    (visible "hmac") _ respect selected valid fire q hq dirty
  exact ⟨ep,mem,τ,j,Tickets.earlier lt,made,bad⟩

include layout valid accept

theorem verify {i r σ} (fire : Fired T ex i r σ) {p : Fact TheoryTerm} (hp : p ∈ r.premises)
    {m v} (h : checkIn r p (Exchange.client p.name) m v = true)
    (transcript : ex.trace.actionOccursAt (row "CTranscript"
      [enc σ (arg p 0),enc σ (arg p 1),lit (side (Exchange.client p.name)),enc σ (full m v)]) (tick i))
    (nonces : ex.trace.actionOccursAt (row "CNonces" [enc σ (arg p 0),enc σ (arg p 1),
      lit (side (Exchange.client p.name)),enc σ (ttPair (arg p 5) (arg p 6))]) (tick i)) :
    Accepted T ex (tick i) (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (side (Exchange.client p.name))) := by
  simp only [checkIn,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mature,_⟩,stage⟩,sideEq⟩,step⟩,decl⟩,typed⟩,eq⟩,q,hq,x,hx,hit⟩ := h
  let c := Exchange.client p.name
  have same : enc σ v = enc σ (mac (!c) (arg p 19) m) :=
    accept _ _ (Term.inst_built ok.natsyms fire.sorted _ decl) (Term.inst_built ok.natsyms fire.sorted _ typed)
      _ ((fire.firingAt valid).action _ eq)
  rw [FinishedMAC.digest] at same
  have ctx := layout.conditions.traffic.secrets.cert.complete
  have bound := Flight.extend (Flight.held.mp (Flight.atState ctx.handshake valid fire p hp) mature) step
  obtain ⟨chain,record⟩ := Signed.state ctx.identity.toSigned valid fire p hp stage
  rw [sideEq] at record
  unfold full at transcript
  rw [Transcript.encPair,Transcript.encPair,same] at transcript
  rw [Transcript.encPair] at nonces
  refine ⟨c,_,_,_,_,_,rfl,bound,?_,Transcript.extend chain step,record,transcript,nonces⟩
  split at hit
  · exact observe valid fire same hq hx (List.contains_iff_mem.mp hit)
  · contradiction

theorem accepted {id a who b status t}
    (seen : ex.trace.actionOccursAt (row "CIdentity" [id,a,who,join b status]) t) :
    Accepted T ex t id a who := by
  obtain ⟨ep,mem,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have h := List.all_eq_true.mp layout.identities _ mem
  simp only [FinishedMAC.incoming,FinishedMAC.receiver,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨p,hp,args,f,hf,⟨⟨form,nonces⟩,check⟩⟩ := h
  have cols : ep.2.args.map (enc σ) = [id,a,who,join b status] := congrArg Fact.args eq
  rw [args] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,rfl,_⟩ := cols
  have event := (fire.firingAt valid).action _ hf
  rw [form] at event
  exact verify layout valid accept fire hp check event ((fire.firingAt valid).action _ nonces)

#tamarin_check_axioms accepted
end TLS13Draft21.Reception
