import External.tls13_draft21.Shared.KeySchedule.Traffic

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.SessionAuthentication
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Signed (ttPair)
open Traffic (commit)

def Recorded (T : Theory) (ex : Exe) (t : Rat) (id a b kr : Q) :=
  ∃ (c : Bool), ∃ h m mode j,
    kr = Traffic.receive c h m ∧ Flight.Bound T ex t c id a h m mode ∧
    ex.trace.actionOccursAt (row "RMode" [id,a,lit (side c),mode]) t ∧
    j ≤ t ∧ Peer.Event ex.trace j id a (lit (side c)) b

variable {T : Theory} {ex : Exe} (layout : Traffic.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid neq

theorem recorded {id a b kw kr pas t}
    (seen : ex.trace.actionOccursAt
      (row "SessionKey" [id,a,b,join pas (lit "auth"),join kw kr]) t) : Recorded T ex t id a b kr := by
  obtain ⟨ep,he,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have shape := List.all_eq_true.mp layout.sessionKeys ep he
  simp only [Traffic.session,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.contains_iff_mem] at shape
  obtain ⟨p,hp,⟨⟨⟨⟨keys,stage⟩,keyed⟩,args⟩,mode⟩,authenticated⟩ := shape
  have cols : ep.2.args.map (enc σ) = [id,a,b,join pas (lit "auth"),join kw kr] := congrArg Fact.args eq
  rw [args] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,rfl,status,pack⟩ := cols
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  have key := (Transcript.parts pack).2
  have ctx := layout.secrets.cert.complete.handshake
  have flight := Flight.held.mp (Flight.atState ctx valid fire p hp) stage
  obtain ⟨_,master,_⟩ := Derivation.chain valid ctx.kdf fire p hp keyed
  have stored := Traffic.data layout valid neq fire p hp keys
  simp only [Traffic.Data,Transcript.atField,show (p.inst E σ).name = p.name from rfl] at stored
  have receive : kr = Traffic.receive (Exchange.client p.name) (enc σ (arg p 19)) (enc σ (arg p 4)) := by
    have reduce (k : TheoryTerm) : enc σ (Session.rawKey k) =
        Traffic.expand (enc σ k) "adke_wk" (lit "0") := by
      simp only [Session.rawKey,Traffic.expand,enc,Term.inst_app,Term.inst_pub,Fields.applied,List.map_cons,
        List.map_nil,Fields.app,join,lit,Transcript.lit]
      rfl
    rw [← key,reduce,stored.1,master]
    rfl
  have role := (fire.firingAt valid).action _ mode
  by_cases client : Exchange.client p.name = true
  · rw [ite_eq_left client] at authenticated
    obtain ⟨⟨j,lt,idEv⟩,fixed⟩ := stored.2 client
    refine ⟨_,_,_,_,j,receive,flight,role,Std.le_of_lt lt,"CIdentity",.inl rfl,?_⟩
    simp only [Bool.or_eq_true,beq_iff_eq] at authenticated
    rcases authenticated with same | na
    · rw [same] at status
      rw [commit,status] at idEv
      exact ⟨pas,idEv⟩
    · rw [commit,fixed (congrArg (enc σ) na)] at idEv
      exact ⟨_,idEv⟩
  · rw [ite_eq_right client] at authenticated
    have h := Traffic.identityAt ((fire.firingAt valid).action _ (List.contains_iff_mem.mp authenticated))
    rw [commit,status] at h
    exact ⟨_,_,_,_,_,receive,flight,role,Std.le_refl _,"CIdentity",.inl rfl,pas,h⟩

include accept

/-- Long-term and ephemeral keys need protection until the local session-key
event. PSK releases are excluded up to the knowledge event. -/
theorem hidden {t id a b kr w} (session : Recorded T ex t id a b kr)
    (clean : HandshakeSecret.Clean ex a b t) (safe : Inheritance.Private ex a b w)
    (seen : ex.trace.actionOccursAt (row "K" [kr]) w) : False := by
  obtain ⟨c,h,m,md,j,rfl,bound,_,le,event⟩ := session
  obtain ⟨_,_,_,_,rhs,_⟩ := bound
  exact HandshakeSecret.hidden layout.secrets valid neq accept event rhs (clean.prior le) safe
    (Traffic.fromKey layout valid (Traffic.used layout valid seen))

#tamarin_check_axioms recorded
#tamarin_check_axioms hidden
end TLS13Draft21.SessionAuthentication
