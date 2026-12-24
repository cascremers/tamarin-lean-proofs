import External.tls13_draft21.proofs.injective_auth.Stream

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.StreamKeys
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join field)
open Signed (ttPair)
open SessionPair (sameRecord sameMessage)
open TLS13Draft21.Stream (raw)

def Presented (ex : Exe) (id a b m : Q) (t : Rat) :=
  ∃ status, ex.trace.actionOccursAt (row "CIdentity" [id,a,lit "client",join b status]) t ∧
    ex.trace.actionOccursAt (row "CTranscript" [id,a,lit "client",m]) t

def Keys (ex : Exe) (c : Bool) (i : Rat) (id a b x y : Q) :=
  ∃ h m, Derivation.Has ex.trace id a (lit (side c)) h ∧
    x = Traffic.receive (!c) h m ∧ y = Traffic.receive c h m ∧
    (c = false → ∃ j, ex.trace.actionOccursAt (row "RTranscript" [id,a,lit "server",m]) j) ∧
    (c = true → ∃ j, j < i ∧ Presented ex id a b m j)

variable {T : Theory} {ex : Exe} (layout : Stream.Layout T) (valid : Valid T ex)

include layout valid

private theorem commitment {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (isClient : p.name = "F_State_C3") :
    ∃ j, j < tick i ∧ Presented ex (field (p.inst E σ) 0) (field (p.inst E σ) 1)
      (field (p.inst E σ) 2) (field (p.inst E σ) 4) j := by
  obtain ⟨ep,he,τ,j,lt,here,same⟩ := fire.origin valid p hp
  obtain ⟨q,hq,mc⟩ := List.mem_flatMap.mp he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mc
  have name := congrArg Fact.name same
  change f.name = p.name at name
  have h := List.all_eq_true.mp (List.all_eq_true.mp layout.keys.anchors.clients _ hq) _ (List.mem_filter.mp hf).1
  simp only [Anchor.client,name.trans isClient,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rw [← same]
  simp only [Transcript.atField]
  have id := Traffic.identityAt ((here.firingAt valid).action _ h.1.1)
  have transcript := (here.firingAt valid).action _ h.1.2
  rw [Traffic.commit,name,isClient] at id
  unfold Anchor.commit at transcript
  rw [name,isClient] at transcript
  exact ⟨tick j,Tickets.earlier lt,_,id,transcript⟩

private theorem streamKey {i r σ} (fire : Fired T ex i r σ) {s : Fact TheoryTerm}
    (mem : s ∈ r.premises) (name : s.name = "SendStream") {id a b status keys who h m}
    (eq : enc σ (arg s 0) = id)
    (event : ex.trace.actionOccursAt (row "SessionKey" [id,a,b,status,keys]) (tick i))
    (rhs : Derivation.Has ex.trace id a who h)
    (sent : ∃ j, ex.trace.actionOccursAt (row "RTranscript" [id,a,lit "server",m]) j) :
    enc σ (arg s 4) = Traffic.receive true h m := by
  let ctx := layout.keys.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  have history := Stream.before layout valid fire s mem (show Stream.watch s.name = true by rw [name]; rfl)
  simp only [Transcript.atField,eq] at history
  rcases history with ⟨j,_,_,_,_,lt,past⟩ | ⟨_,_,_,_,_,other,seen,derived⟩
  · have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
    have same := IndexedBudget.uniqueTime (T := theory T) _ _ layout.once ctx.clean tr id rfl rfl past event
    exact False.elim (Rat.ne_of_lt lt same)
  obtain ⟨_,record⟩ := sent
  rw [derived,Lineage.rhsUnique ctx valid other rhs,sameMessage layout.keys valid seen record]

theorem recorded {id a b status x y i j n c}
    (session : ex.trace.actionOccursAt (row "SessionKey" [id,a,b,status,join x y]) i)
    (nonces : ex.trace.actionOccursAt (row "RNonces" [id,a,lit (side c),n]) j) :
    Keys ex c i id a b x y := by
  obtain ⟨ep,he,σ,t,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid session
  have shape := List.all_eq_true.mp layout.keys.outputs ep he
  simp only [Stream.output,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true'] at shape
  obtain ⟨p,hp,⟨⟨⟨⟨keys,stage⟩,keyed⟩,role⟩,args⟩,auth⟩ := shape
  have cols : ep.2.args.map (enc σ) = [id,a,b,status,join x y] := congrArg Fact.args eq
  rw [args] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,rfl,rfl,pack⟩ := cols
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  let line := layout.keys.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  obtain ⟨_,u,rowSeen⟩ := Signed.state line.toSigned valid fire p hp stage
  rw [role] at rowSeen
  have sideEq := Witness.sideEq (sameRecord layout.keys valid nonces rowSeen).1
  subst c
  obtain ⟨_,master,hkey⟩ := Derivation.chain valid line.kdf fire p hp keyed
  have role' : Tickets.side p.name = side (Exchange.client p.name) := by
    rcases (show p.name = "F_State_C3" ∨ p.name = "F_State_S3" by
      simpa only [Session.atKeys,Session.client,Bool.or_eq_true,beq_iff_eq] using keys) with e | e <;> rw [e] <;> rfl
  rw [role'] at hkey
  have info := KeyPair.data layout.keys valid fire p hp keys
  simp only [KeyPair.Data,Transcript.atField,show (p.inst E σ).name = p.name from rfl] at info
  refine ⟨_,_,hkey,?_,?_,info.2,?_⟩
  · rw [← (Transcript.parts pack).1]
    rcases auth with direct | ⟨server,s,mem,⟨name,tid⟩,key⟩
    · rw [direct,raw,info.1,master]
      rfl
    · rw [← key,server]
      exact streamKey layout valid fire mem name (congrArg (enc σ) tid) session hkey (info.2 server)
  · rw [← (Transcript.parts pack).2,raw,info.1,master]
    rfl
  · intro client
    have name : p.name = "F_State_C3" := by
      rcases (show p.name = "F_State_C3" ∨ p.name = "F_State_S3" by
        simpa only [Session.atKeys,Session.client,Bool.or_eq_true,beq_iff_eq] using keys) with e | e
      · exact e
      · rw [e] at client
        contradiction
    have event := commitment layout valid fire p hp name
    simp only [Transcript.atField] at event
    exact event

#tamarin_check_axioms recorded
end TLS13Draft21.StreamKeys
