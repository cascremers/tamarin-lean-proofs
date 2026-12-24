import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HandsetHomeLink
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.HomeHandsetLink
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HandsetHomeLink
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HomeHandsetLink
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.HomeStartLink

namespace CorpusLarge.Prose.HomeAgreement
open Tamarin.Semantics Derivation
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

inductive Side | remote | home deriving DecidableEq
inductive Field | service | subscriber | master | identifier | network deriving DecidableEq

def Side.name : Side → String | .remote => "remote" | .home => "HN"
def Side.other : Side → Side | .remote => .home | .home => .remote

def tag : Variant → Field → String
  | _, .service => "RSC"
  | _, .subscriber => "supi"
  | _, .network => "PLMNID"
  | .cp, .master => "CP_PRUK"
  | .up, .master => "UP_PRUK"
  | .cp, .identifier => "CP_PRUKID"
  | .up, .identifier => "UP_PRUKID"

def finishRule : Variant → Side → Rule
  | .cp,.remote => Variant.cp.theory.rules[36]
  | .cp,.home => Variant.cp.theory.rules[38]
  | .up,.remote => Variant.up.theory.rules[26]
  | .up,.home => Variant.up.theory.rules[28]

def peerRule : Variant → Side → Field → Rule
  | .cp,.remote,_ => Variant.cp.theory.rules[30]
  | .cp,.home,_ => Variant.cp.theory.rules[24]
  | .up,.remote,_ => Variant.up.theory.rules[21]
  | .up,.home,.service | .up,.home,.subscriber => Variant.up.theory.rules[18]
  | .up,.home,_ => Variant.up.theory.rules[24]

def slots : Variant → Side → Field → Nat × Nat
  | .cp, .remote => fun
    | .service => (19,2)
    | .subscriber => (20,5)
    | .master => (21,3)
    | .identifier => (22,4)
    | .network => (23,6)
  | .cp, .home => fun
    | .service => (6,3)
    | .subscriber => (7,4)
    | .master => (8,5)
    | .identifier => (9,6)
    | .network => (10,7)
  | .up, .remote => fun
    | .service => (19,8)
    | .subscriber => (20,11)
    | .master => (21,9)
    | .identifier => (22,10)
    | .network => (23,12)
  | .up, .home => fun
    | .service => (1,1)
    | .subscriber => (2,2)
    | .master => (3,13)
    | .identifier => (4,14)
    | .network => (5,15)

def committed (m : Variant) (d : Side) (p : Field) := ((finishRule m d).actions[(slots m d p).1]?).getD ⟨"",false,[]⟩
def running (m : Variant) (d : Side) (p : Field) := ((peerRule m d p).actions[(slots m d p).2]?).getD ⟨"",false,[]⟩
def home (_ : Side) (σ : GSubst FV PV) := fr σ "idHN"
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
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.supi)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUK)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.PLMNID)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.supi)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUK)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.CP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := CP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .cp _ _ _ h.PLMNID)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.supi)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUK)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HandsetHomeLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.PLMNID)⟩
  · cases p
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HomeStartLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.RSC)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HomeStartLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.supi)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUK)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.UP_PRUKID)⟩
    · obtain ⟨j,τ,lt,send,h⟩ := UP_5G_Prose_authentication_protocol.HomeHandsetLink.origin valid finish clean hidden
      exact ⟨j,τ,lt,send,three h.actor h.peer (AgreementEvents.dataCong .up _ _ _ h.PLMNID)⟩

include valid in
theorem quietAt (d : Side) {i σ} (finish : Execution.Fired m.theory ex i (finishRule m d) σ)
    (clean : ¬ AgreementEvents.Compromised m ex ((i+1 : Nat) : Rat)) : QuietHome m ex (m.cls (home d σ)) := by
  intro ρ reg eq
  apply quietHome (m := m) valid (home := m.cls (home d σ)) _ clean reg eq
  cases m <;> cases d
  · exact (finish.firingAt valid).action (Variant.cp.theory.rules[36].actions[26]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.cp.theory.rules[38].actions[14]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.up.theory.rules[26].actions[26]) (List.getElem_mem ..)
  · exact (finish.firingAt valid).action (Variant.up.theory.rules[28].actions[8]) (List.getElem_mem ..)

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

end CorpusLarge.Prose.HomeAgreement
