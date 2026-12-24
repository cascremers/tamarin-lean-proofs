import External.tls13_draft21.Shared.KeySchedule.KeyPair

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.SessionPair
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Signed (ttPair)
open Session (index)

def Keys (ex : Exe) (c : Bool) (i : Rat) (id a b status x y : Q) :=
  ∃ h m, Derivation.Has ex.trace id a (lit (side c)) h ∧
    x = Traffic.receive (!c) h m ∧ y = Traffic.receive c h m ∧
    (c = false → ∃ j, ex.trace.actionOccursAt (row "RTranscript" [id,a,lit "server",m]) j) ∧
    (c = true → ∀ pas, status = join pas (lit "auth") →
      ∃ j, j < i ∧ Anchor.Presented ex id a (lit (side c)) b m j)

variable {T : Theory} {ex : Exe}

section
variable {output : Rule × Fact TheoryTerm → Bool}
    (layout : KeyPair.Checked T output) (valid : Valid T ex)

include layout valid

theorem sameRecord {id a b c d n m i j}
    (l : ex.trace.actionOccursAt (row "RNonces" [id,a,c,n]) i)
    (r : ex.trace.actionOccursAt (row "RNonces" [id,b,d,m]) j) : c = d ∧ n = m := by
  let ctx := layout.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := IndexedBudget.uniqueTime (T := theory T) _ _ ctx.registered ctx.clean tr id rfl rfl l r
  subst j
  have same := Theory.sameTimeAction (T := theory T) tr "RNonces" ctx.singles rfl rfl l r
  exact ⟨Option.some.inj (col same 2),Option.some.inj (col same 3)⟩

theorem sameMessage {id a b c d n m i j}
    (l : ex.trace.actionOccursAt (row "RTranscript" [id,a,c,n]) i)
    (r : ex.trace.actionOccursAt (row "RTranscript" [id,b,d,m]) j) : n = m := by
  let ctx := layout.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := IndexedBudget.uniqueTime (T := theory T) _ _ layout.unique ctx.clean tr id rfl rfl l r
  subst j
  have same := Theory.sameTimeAction (T := theory T) tr "RTranscript" layout.singles rfl rfl l r
  exact Option.some.inj (col same 3)

end

theorem recorded (layout : KeyPair.Layout T) (valid : Valid T ex) (neq : Identity.NoEqual ex.trace) {id a b status x y i j n c}
    (session : ex.trace.actionOccursAt (row "SessionKey" [id,a,b,status,join x y]) i)
    (nonces : ex.trace.actionOccursAt (row "RNonces" [id,a,lit (side c),n]) j) :
    Keys ex c i id a b status x y := by
  obtain ⟨ep,he,σ,t,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid session
  have shape := List.all_eq_true.mp layout.outputs ep he
  simp only [KeyPair.session,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true'] at shape
  obtain ⟨p,hp,⟨⟨⟨⟨keys,stage⟩,keyed⟩,role⟩,args⟩,auth⟩ := shape
  have cols : ep.2.args.map (enc σ) = [id,a,b,status,join x y] := congrArg Fact.args eq
  rw [args] at cols
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at cols
  obtain ⟨rfl,rfl,rfl,rfl,pack⟩ := cols
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  let line := layout.anchors.witnesses.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  obtain ⟨_,u,rowSeen⟩ := Signed.state line.toSigned valid fire p hp stage
  rw [role] at rowSeen
  have sideEq := Witness.sideEq (sameRecord layout valid nonces rowSeen).1
  subst c
  obtain ⟨_,master,hkey⟩ := Derivation.chain valid line.kdf fire p hp keyed
  have role' : Tickets.side p.name = side (Exchange.client p.name) := by
    rcases (show p.name = "F_State_C3" ∨ p.name = "F_State_S3" by
      simpa only [Session.atKeys,Session.client,Bool.or_eq_true,beq_iff_eq] using keys) with e | e <;> rw [e] <;> rfl
  rw [role'] at hkey
  have info := KeyPair.data layout valid fire p hp keys
  simp only [KeyPair.Data,Transcript.atField,show (p.inst E σ).name = p.name from rfl] at info
  have raw (z : TheoryTerm) : enc σ (Session.rawKey z) =
      Traffic.expand (enc σ z) "adke_wk" (lit "0") := by
    simp only [Session.rawKey,Traffic.expand,enc,Term.inst_app,Term.inst_pub,Fields.applied,List.map_cons,
      List.map_nil,Fields.app,join,lit,Transcript.lit]
    rfl
  refine ⟨_,_,hkey,?_,?_,info.2,?_⟩
  · rw [← (Transcript.parts pack).1,raw,info.1,master]
    rfl
  · rw [← (Transcript.parts pack).2,raw,info.1,master]
    rfl
  · intro client pas status
    obtain ⟨name,why⟩ := auth.resolve_left (by simp [client])
    have anchor := Anchor.fromClient layout.anchors valid neq fire p hp name
    simp only [Anchor.ClientState,Transcript.atField,show (p.inst E σ).name = p.name from rfl] at anchor
    apply anchor
    rcases why with copy | fixed
    · rw [copy] at status
      exact .inl ⟨pas,status⟩
    · exact .inr (congrArg (enc σ) fixed)

#tamarin_check_axioms recorded
#tamarin_check_axioms sameMessage
end TLS13Draft21.SessionPair
