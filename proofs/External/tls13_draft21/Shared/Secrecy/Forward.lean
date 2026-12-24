import External.tls13_draft21.Shared.Authentication.Anchor

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Forward
open Tamarin.Semantics Marks Credentials
open Transcript (join)
open Flight (Bound)

theorem finish {T ex t c id a k m md}
    (h : Bound T ex t c id a k m md) :
    Bound T ex t c id a k (FinishedMAC.complete c k m) md := by
  obtain ⟨psk,x,xy,secret,rhs,⟨ch,sh,messages,bind,share⟩,rest⟩ := h
  have tag : lit "20" ≠ lit "2" := different (a := "20") (b := "2") (by decide)
  exact ⟨psk,x,xy,secret,rhs,⟨ch,sh,Hellos.Prefix.more messages tag _,bind,share⟩,rest⟩

variable {T : Theory} {ex : Exe} (layout : Anchor.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout valid neq accept

theorem peerKey {t id a b c m} (commit : Anchor.Presented ex id a (lit (side c)) b m t)
    (clean : HandshakeSecret.Clean ex a b t) (safe : Inheritance.Private ex a b t) :
    ∃ j other l md, j < t ∧ Bound T ex j (!c) other b l m md := by
  obtain ⟨s,event,seen⟩ := commit
  let ag := layout.witnesses.agreement
  obtain ⟨d,k,p,_,_,_,j,other,md,eq,_,localMsg,_,lt,peerBound,_⟩ :=
    Agreement.handshake ag valid neq accept event clean safe
  obtain rfl := Witness.sideEq eq
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have same := Theory.sameTimeAction (T := theory T) tr "CTranscript" ag.transcript rfl rfl seen localMsg
  have messages : m = FinishedMAC.complete (!c) k p := Option.some.inj (col same 3)
  subst m
  exact ⟨j,other,k,md,lt,finish peerBound⟩

/-- After authentication, later PSK disclosure cannot expose a receive key
whose matching DH inputs were both erased before the session event. -/
theorem hidden {t id a b pas kw kr who mode w}
    (seen : ex.trace.actionOccursAt
      (row "SessionKey" [id,a,b,join pas (lit "auth"),join kw kr]) t)
    (negotiated : ex.trace.actionOccursAt (row "RMode" [id,a,who,mode]) t)
    (clean : HandshakeSecret.Clean ex a b t) (safe : Inheritance.Private ex a b t)
    (dh : mode ≠ lit "0") (known : ex.trace.actionOccursAt (row "K" [kr]) w) : False := by
  let ctx := layout.witnesses.agreement.messages.conditions.traffic
  obtain ⟨c,k,m,u,rfl,le,bound,commit⟩ := Anchor.linked layout valid neq seen negotiated
  have earlier : Inheritance.Private ex a b u :=
    fun x z j owner lt => safe x z j owner (Std.lt_of_lt_of_le lt le)
  obtain ⟨j,other,l,md,lt,paired⟩ := peerKey layout valid neq accept commit (clean.prior le) earlier
  have remote := PairSecret.before (Std.lt_of_lt_of_le lt le) clean.peer
  have secret := Flight.hidden ctx.secrets.cert.complete.handshake valid bound paired rfl dh clean.own remote w
  obtain ⟨d,h,q,_,_,rfl,session,_⟩ := SessionAuthentication.recorded ctx valid neq seen
  have used := Traffic.fromKey ctx valid (Traffic.used ctx valid known)
  obtain ⟨_,_,_,_,localRhs,_⟩ := bound
  obtain ⟨_,_,_,_,rhs,_⟩ := session
  rw [Lineage.rhsUnique ctx.secrets.cert.complete.identity.toLineage valid rhs localRhs] at used
  exact secret used

#tamarin_check_axioms hidden
end TLS13Draft21.Forward
