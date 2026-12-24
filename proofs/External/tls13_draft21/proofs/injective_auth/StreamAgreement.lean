import External.tls13_draft21.proofs.injective_auth.StreamKeys

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.StreamAgreement
open Tamarin.Semantics Marks Credentials
open Transcript (join)
open SessionPair (sameRecord sameMessage)

variable {T : Theory} {ex : Exe} (layout : Stream.Layout T) (issued : Issuance.Layout T) (valid : Valid T ex)
    (neq : Identity.NoEqual ex.trace) (accept : Finished.Accepts ex.trace)

include layout issued valid neq accept

/-- Identify the server named by the nonce pair with the server that sent
the authenticated Finished message. This pins down the transcript and the
handshake secret used to derive both directions of application traffic. -/
theorem agree {id id' a b a' b' n x y x' y' status status' i j k l}
    (client : ex.trace.actionOccursAt
      (row "SessionKey" [id,a,b,status,join x y]) i)
    (cs : ex.trace.actionOccursAt (row "RNonces" [id,a,lit "client",n]) j)
    (server : ex.trace.actionOccursAt (row "SessionKey" [id',b',a',status',join x' y']) k)
    (ss : ex.trace.actionOccursAt (row "RNonces" [id',b',lit "server",n]) l)
    (clean : HandshakeSecret.Clean ex a b i) (safe : Inheritance.Private ex a b i) :
    join x y = join y' x' := by
  obtain ⟨hc,mc,rhc,rfl,rfl,_,anchor⟩ :=
    StreamKeys.recorded layout valid (c := true) client cs
  obtain ⟨hs,ms,rhs,rfl,rfl,posted,_⟩ :=
    StreamKeys.recorded layout valid (c := false) server ss
  obtain ⟨t,lt,pas,identity,commit⟩ := anchor rfl
  have early : Inheritance.Private ex a b t :=
    fun z v u owner prior => safe z v u owner (Std.lt_trans prior lt)
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  let ag := layout.keys.anchors.witnesses.agreement
  let line := ag.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  obtain ⟨sender,c,h,m,_,nc,ns,_,other,_,role,localBound,localMsg,localNonce,_,peerBound,peerMsg,u,peerNonce,_⟩ :=
    ClientAgreement.handshake issued valid neq accept identity (clean.prior (Std.le_of_lt lt)) early
  obtain rfl := Witness.sideEq (c := true) role
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨v,record⟩,_,nonceCommit⟩ :=
    Reception.accepted ag.messages valid accept identity
  have cn := Theory.sameTimeAction (T := theory T) tr "CNonces" ag.nonces rfl rfl nonceCommit localNonce
  have eq : n = join nc ns := (sameRecord layout.keys valid cs record).2.trans (Option.some.inj (col cn 3))
  subst n
  have time := Witness.unique layout.keys.anchors.witnesses valid peerNonce ss
  subst u
  have named := Theory.sameTimeAction (T := theory T) tr "RNonces" line.singles rfl rfl peerNonce ss
  have sameId : other = id' := Option.some.inj (col named 0)
  subst other
  have cm := Theory.sameTimeAction (T := theory T) tr "CTranscript" ag.transcript rfl rfl commit localMsg
  have transcript : mc = FinishedMAC.complete false h m := Option.some.inj (col cm 3)
  obtain ⟨_,sent⟩ := posted rfl
  have same : ms = mc := (sameMessage layout.keys valid sent peerMsg).trans transcript.symm
  obtain ⟨_,_,_,_,own,_⟩ := localBound
  obtain ⟨_,_,_,_,otherKey,_⟩ := peerBound
  have key := (Lineage.rhsUnique line valid rhs otherKey).trans (Lineage.rhsUnique line valid rhc own).symm
  rw [same,key]
  rfl

#tamarin_check_axioms agree
end TLS13Draft21.StreamAgreement
