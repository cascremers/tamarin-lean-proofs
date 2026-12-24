import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HandsetCompletionLink
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HandsetCommandLink
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.RelayCompletionLink
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HandsetCompletionLink
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.RelayCompletionLink

namespace CorpusLarge.Prose.PeerAgreement
open Tamarin.Semantics Derivation
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

inductive Side | remote | relay deriving DecidableEq
inductive Field | sessionId | session | encryption | integrity | identifier | network | service | capability | control | user deriving DecidableEq

def Side.name : Side → String | .remote => "remote" | .relay => "relay"
def Side.other : Side → Side | .remote => .relay | .relay => .remote

def tag : Variant → Field → String
  | _, .sessionId => "K_sessID"
  | _, .session => "K_relay_sess"
  | _, .encryption => "K_relay_enc"
  | _, .integrity => "K_relay_int"
  | _, .service => "RSC"
  | _, .capability => "SeCap"
  | _, .control => "CPsecurity_policy"
  | _, .user => "UPsecurity_policy"
  | .cp, .identifier => "CP_PRUKID"
  | .up, .identifier => "UP_PRUKID"
  | .cp, .network => "K_NRprose"
  | .up, .network => "K_NRp"

def finishRule : Variant → Side → Rule
  | .cp,.remote => Variant.cp.theory.rules[36]
  | .cp,.relay => Variant.cp.theory.rules[35]
  | .up,.remote => Variant.up.theory.rules[26]
  | .up,.relay => Variant.up.theory.rules[25]

def peerRule : Variant → Side → Field → Rule
  | .cp,.remote,.user => Variant.cp.theory.rules[35]
  | .cp,.remote,_ => Variant.cp.theory.rules[32]
  | .cp,.relay,_ => Variant.cp.theory.rules[34]
  | .up,.remote,_ => Variant.up.theory.rules[25]
  | .up,.relay,_ => Variant.up.theory.rules[24]

/-- Positions of the corresponding commit and running events in the source rules. -/
def slots : Variant → Side → Field → Nat × Nat
  | .cp, .remote => fun
    | .sessionId => (9,0)
    | .session => (10,1)
    | .encryption => (11,2)
    | .integrity => (12,3)
    | .identifier => (13,4)
    | .network => (17,8)
    | .service => (14,5)
    | .capability => (18,6)
    | .control => (15,7)
    | .user => (16,22)
  | .cp, .relay => fun
    | .sessionId => (2,2)
    | .session => (3,3)
    | .encryption => (4,4)
    | .integrity => (5,5)
    | .identifier => (0,0)
    | .network => (9,9)
    | .service => (1,1)
    | .capability => (6,6)
    | .control => (7,7)
    | .user => (8,8)
  | .up, .remote => fun
    | .sessionId => (9,17)
    | .session => (10,18)
    | .encryption => (11,19)
    | .integrity => (12,20)
    | .identifier => (13,21)
    | .network => (14,22)
    | .service => (15,23)
    | .capability => (16,24)
    | .control => (17,25)
    | .user => (18,16)
  | .up, .relay => fun
    | .sessionId => (3,6)
    | .session => (4,7)
    | .encryption => (5,8)
    | .integrity => (6,9)
    | .identifier => (0,3)
    | .network => (1,4)
    | .service => (2,5)
    | .capability => (7,10)
    | .control => (8,11)
    | .user => (9,12)

def committed (m : Variant) (d : Side) (p : Field) := ((finishRule m d).actions[(slots m d p).1]?).getD ⟨"",false,[]⟩
def running (m : Variant) (d : Side) (p : Field) := ((peerRule m d p).actions[(slots m d p).2]?).getD ⟨"",false,[]⟩
def home (d : Side) (σ : GSubst FV PV) := match d with | .remote => fr σ "idHN" | .relay => v σ "idHN"
def swapped {α} : List α → List α | a::b::t => b::a::t | xs => xs

private theorem three {α} {a b c x y z : α} (ha : a = x) (hb : b = y) (hc : c = z) : [a,b,c] = [x,y,z] := by
  rw [ha,hb,hc]

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)

include valid in
theorem origin (d : Side) (p : Field) {i σ} (finish : Execution.Fired m.theory ex i (finishRule m d) σ)
    (clean : NoChannelLeak m ex) (hidden : QuietHome m ex (m.cls (home d σ))) :
    ∃ j τ, j < i ∧ Execution.Fired m.theory ex j (peerRule m d p) τ ∧
      ((running m d p).inst m.equations τ).args = swapped ((committed m d p).inst m.equations σ).args := by
  cases m <;> cases d
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_sessID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_sess)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_enc)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_int)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_NRprose)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.SeCap)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCommandLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CPsecurity_policy)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.UPsecurity_policy)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_sessID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_sess)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_enc)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_relay_int)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.K_NRprose)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.SeCap)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CPsecurity_policy)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.UPsecurity_policy)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_sessID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_sess)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_enc)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_int)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_NRp)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.SeCap)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.CPsecurity_policy)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UPsecurity_policy)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_sessID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_sess)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_enc)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_relay_int)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.K_NRp)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.SeCap)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.CPsecurity_policy)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.RelayCompletionLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UPsecurity_policy)⟩

include valid in
theorem quietAt (d : Side) {i σ} (finish : Execution.Fired m.theory ex i (finishRule m d) σ)
    (clean : ¬ AgreementEvents.Compromised m ex ((i+1 : Nat) : Rat)) : QuietHome m ex (m.cls (home d σ)) := by
  intro ρ reg eq
  apply quietHome (m := m) valid (home := m.cls (home d σ)) _ clean reg eq
  cases m <;> cases d
  · exact (finish.firingAt valid).action (Variant.cp.theory.rules[36].actions[26]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.cp.theory.rules[35].actions[25]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.up.theory.rules[26].actions[26]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.up.theory.rules[25].actions[28]) (List.getElem_mem ..)

theorem sourceSite (m : Variant) (d : Side) (p : Field) :
    AgreementEvents.Candidate m d.name d.other.name (some (tag m p)) = [(finishRule m d,committed m d p)] := by
  cases m <;> cases d <;> cases p <;> rfl

theorem runningMem (m : Variant) (d : Side) (p : Field) : running m d p ∈ (peerRule m d p).actions := by
  cases m <;> cases d <;> cases p <;> decide +kernel

private theorem runningFact (m : Variant) (d : Side) (p : Field) (τ : GSubst FV PV) :
    (running m d p).inst m.equations τ = row "Running" ((running m d p).inst m.equations τ).args := by
  cases m <;> cases d <;> cases p <;> rfl

include valid in
theorem agreement (d : Side) (p : Field) (clean : NoChannelLeak m ex) {x y z : M} {t}
    (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (AgreementEvents.data d.name d.other.name (tag m p) z)]) t)
    (absent : ¬ AgreementEvents.Compromised m ex t) :
    ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls (AgreementEvents.data d.name d.other.name (tag m p) z)]) u ∧ u < t := by
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := AgreementEvents.captureData (m := m) valid _ _ _ seen
  rw [sourceSite] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨j,τ,lt,send,same⟩ := origin valid d p finish clean (quietAt valid d finish absent)
  have run := (send.firingAt valid).action (running m d p) (runningMem m d p)
  rw [runningFact m d p τ,same,args] at run
  exact ⟨_,run,by exact_mod_cast (show j+1 < i+1 by omega)⟩

end CorpusLarge.Prose.PeerAgreement
