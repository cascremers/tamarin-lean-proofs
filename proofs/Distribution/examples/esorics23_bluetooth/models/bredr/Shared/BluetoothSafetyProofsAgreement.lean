import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsIssued
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace Bluetooth.Contents
open Tamarin.Semantics Exposure
open Classical
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev header (σ : GS) :=
  [addr σ "idI",addr σ "capI",addr σ "idR",addr σ "capR",sub σ "pkI",sub σ "pkR",sub σ "dh"]
abbrev reverseHeader (σ : GS) :=
  [addr σ "idR",addr σ "capR",addr σ "idI",addr σ "capI",sub σ "pkR",sub σ "pkI",sub σ "dh"]
abbrev dataI (σ : GS) :=
  header σ ++ [nonce σ "ni",sub σ "nr",sub σ "ri",sub σ "rr"]
abbrev dataR (σ : GS) :=
  reverseHeader σ ++ [nonce σ "nr",sub σ "ni",sub σ "rr",sub σ "ri"]

/-- Obligations specific to the mechanism authenticating the public shares. -/
structure Agreement (s : Reading) (ex : Ex) : Prop where
  safe : SafeInputs s ex
  secretI : ∀ {i σ}, Fire s ex i (rf 30) σ → Bluetooth.DH.Secret (observed ex (sub σ "dh"))
  secretR : ∀ {i σ}, Fire s ex i (rf 31) σ → Bluetooth.DH.Secret (Bluetooth.DH.left (observed ex (cls (keyR σ))))
  onceI : ∀ {i j σ τ}, Fire s ex i (rf 27) σ → Fire s ex j (rf 27) τ → i = j
  onceR : ∀ {i j σ τ}, Fire s ex i (rf 29) σ → Fire s ex j (rf 29) τ → i = j
  distinct : ∀ {i σ}, Fire s ex i (rf 27) σ → nonce σ "ni" ≠ sub σ "nr" ∨ sub σ "ri" ≠ sub σ "rr"
  distinctR : ∀ {i σ}, Fire s ex i (rf 29) σ → nonce σ "nr" ≠ sub σ "ni" ∨ sub σ "ri" ≠ sub σ "rr"
  shares : ∀ {i j σ τ}, Fire s ex i (rf 27) σ → Fire s ex j (rf 29) τ →
    sub σ "dh" = sub τ "dh" → sub σ "pkI" = sub τ "pkI" ∧ sub σ "pkR" = sub τ "pkR"

variable {s : Reading} {ex : Ex} {i j : Nat} {σ τ : GS}

theorem headerReverse {σ τ : GS} : header σ = header τ ↔ reverseHeader σ = reverseHeader τ := by
  simp only [header,reverseHeader,List.cons.injEq]
  grind

theorem dataI_eq (once : Agreement s ex) (a : Fire s ex i (rf 27) σ) (b : Fire s ex j (rf 27) τ) :
    dataI σ = dataI τ := by
  obtain rfl := once.onceI a b
  have eq := a.same.symm.trans b.same
  have same : ((rf 27).premises[0].inst E σ) = ((rf 27).premises[0].inst E τ) := by
    have h := congrArg (fun r : GroundRuleInstance FV PV E => r.premises[0]?) eq
    exact Option.some.inj h
  exact congrArg (fun p : Row => p.args) same

theorem dataR_eq (once : Agreement s ex) (a : Fire s ex i (rf 29) σ) (b : Fire s ex j (rf 29) τ) :
    dataR σ = dataR τ := by
  obtain rfl := once.onceR a b
  have eq := a.same.symm.trans b.same
  have same : ((rf 29).premises[0].inst E σ) = ((rf 29).premises[0].inst E τ) := by
    have h := congrArg (fun r : GroundRuleInstance FV PV E => r.premises[0]?) eq
    exact Option.some.inj h
  exact congrArg (fun p : Row => p.args) same

theorem getInit (valid : Valid s ex) (finish : Fire s ex i (rf 30) σ) :
    ∃ j τ, Fire s ex j (rf 28) τ ∧ header σ = header τ := by
  obtain ⟨ep,found,τ,j,_,step,same⟩ := finish.origin valid (rf 30).premises[0] (.head _)
  have only : s.theory.producers "InitEndedDHKeyCheck" = [(rf 28,(rf 28).conclusions[0])] := by
    cases s <;> rfl
  change ep ∈ s.theory.producers "InitEndedDHKeyCheck" at found
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,step,congrArg (fun f : Row => f.args.take 7) same.symm⟩

theorem getSent (valid : Valid s ex) (finish : Fire s ex i (rf 28) σ) :
    ∃ j τ, Fire s ex j (rf 27) τ ∧ dataI σ = dataI τ := by
  obtain ⟨ep,found,τ,j,_,step,same⟩ := finish.origin valid (rf 28).premises[0] (.head _)
  have only : s.theory.producers "InitSendDHKeyCheck" = [(rf 27,(rf 27).conclusions[0])] := by
    cases s <;> rfl
  change ep ∈ s.theory.producers "InitSendDHKeyCheck" at found
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,step,congrArg (fun f : Row => f.args.take 11) same.symm⟩

theorem getResp (valid : Valid s ex) (finish : Fire s ex i (rf 31) σ) :
    ∃ j τ, Fire s ex j (rf 29) τ ∧ header σ = header τ := by
  obtain ⟨ep,found,τ,j,_,step,same⟩ := finish.origin valid (rf 31).premises[0] (.head _)
  have only : s.theory.producers "RespEndedDHKeyCheck" = [(rf 29,(rf 29).conclusions[0])] := by
    cases s <;> rfl
  change ep ∈ s.theory.producers "RespEndedDHKeyCheck" at found
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,step,headerReverse.mpr (congrArg (fun f : Row => f.args.take 7) same.symm)⟩

theorem fromInit {t : Tag} (h : Issued s ex t) {k m} (ht : t = .mac k m) :
    (∃ i σ, Fire s ex i (rf 27) σ ∧ t = sentI σ) ∨ (∃ i σ, Fire s ex i (rf 29) σ ∧ t = sentR σ) := by
  cases h with
  | initMAC a => exact .inl ⟨_,_,a,rfl⟩
  | respMAC a => exact .inr ⟨_,_,a,rfl⟩
  | _ => contradiction

theorem requiredMAC {t : Tag} {a b c d e f g : M}
    (signed : t = digest (cls a) (cls b) (cls c) (cls d) (cls e) (cls f) (cls g)) :
    ¬Clear t ⟨"In",false,[cls (.app "f3" [a,b,c,d,e,f,g])]⟩ := by
  intro clear
  have h := clear (.inr (.inl rfl)) _ (.head _)
  rw [app] at h
  exact (flag_clear.mp h) signed

theorem bothChecks (valid : Valid s ex) (agree : Agreement s ex) (finish : Fire s ex i (rf 30) σ) :
    ∃ j τ, Fire s ex j (rf 29) τ ∧ header σ = header τ := by
  obtain ⟨k,ρ,recv,hr⟩ := getInit valid finish
  obtain ⟨l,υ,send,hs⟩ := getSent valid recv
  have key : sub σ "dh" = sub ρ "dh" := Option.some.inj (congrArg (·[6]?) hr)
  have secret := agree.secretI finish
  rw [key] at secret
  have secretI : Protected ex (needI ρ) := fun h => Bool.noConfusion (secret.symm.trans (h []).2)
  have tag := issued valid secretI (emitted valid agree.safe secretI recv (rf 28).premises[1]
    (.tail _ (.head _)) (requiredMAC rfl))
  rcases fromInit tag rfl with ⟨j,τ,other,matchI⟩ | ⟨j,τ,other,matchR⟩
  · have same := hs.trans (dataI_eq agree send other)
    have apart := agree.distinct send
    simp only [needI,sentI,digest,Tag.mac.injEq,pairParts,dataI,header,
      List.cons_append,List.nil_append,List.cons.injEq] at same matchI hs
    grind
  have contents := matchR
  simp only [needI,sentR,digest,Tag.mac.injEq,pairParts] at contents
  rw [contents.1] at secret
  have secretR : Protected ex (needR τ) := fun h => Bool.noConfusion (secret.symm.trans (h []).2)
  have proof := issued valid secretR (emitted valid agree.safe secretR other (rf 29).premises[1]
    (.tail _ (.head _)) (requiredMAC rfl))
  rcases fromInit proof rfl with ⟨u,η,sent,matchI⟩ | ⟨u,η,sent,reflected⟩
  · have same := hs.trans (dataI_eq agree send sent)
    have dh : sub υ "dh" = sub τ "dh" := by
      exact (Option.some.inj (congrArg (·[6]?) hs)).symm.trans contents.1
    have shares := agree.shares send other dh
    refine ⟨j,τ,other,hr.trans ?_⟩
    simp only [needR,sentI,digest,Tag.mac.injEq,pairParts,dataI,header,
      List.cons_append,List.nil_append,List.cons.injEq] at same matchI hs ⊢
    grind
  · have same := dataR_eq agree other sent
    have apart := agree.distinctR other
    simp only [needR,sentR,digest,Tag.mac.injEq,pairParts,dataI,dataR,reverseHeader,header,
      List.cons_append,List.nil_append,List.cons.injEq] at same reflected hs
    grind

theorem bothFinishes (valid : Valid s ex) (agree : Agreement s ex) (finish : Fire s ex i (rf 31) σ) :
    ∃ j τ, Fire s ex j (rf 30) τ ∧ header σ = header τ ∧ cls (keyR σ) = cls (keyI τ) := by
  let t := Tag.cipher (cls (literal "init")) (cls (keyR σ))
  have hidden : Protected ex t := fun h => Bool.noConfusion ((agree.secretR finish).symm.trans (h [false]).2)
  have bad : ¬ Clear t ((rf 31).premises[1].inst E σ) := by
    intro clean
    have h := clean (.inr (.inl rfl)) _ (.head _)
    change bits t (cls (.app "senc" [literal "init",keyR σ])) = clear at h
    rw [app] at h
    exact of_decide_eq_false (congrFun h [true]) (show t = .cipher (cls (literal "init")) (cls (keyR σ)) from rfl)
  have checked := issued valid hidden (emitted valid agree.safe hidden finish (rf 31).premises[1]
    (.tail _ (.head _)) bad)
  generalize eq : t = u at checked
  cases checked with
  | initMsg other =>
    obtain ⟨j,σ',peer,matchI⟩ := bothChecks valid agree other
    obtain ⟨k,τ,recv,matchR⟩ := getResp valid finish
    have same := dataR_eq agree recv peer
    have heads : reverseHeader τ = reverseHeader σ' := congrArg (List.take 7) same
    exact ⟨_,_,other,matchR.trans ((headerReverse.mpr heads).trans matchI.symm),(Tag.cipher.inj eq).2⟩
  | respMsg other =>
    have badLabel := samePublic (Tag.cipher.inj eq).1
    exact (show "init".toUTF8 ≠ "resp".toUTF8 by decide) badLabel |>.elim
  | _ => contradiction

set_option maxHeartbeats 8000000
variable {a b c d p q k z : M} {t : Rat}

abbrev proofArg (σ : GS) (i : Nat) (h : i < (rf 29).actions[0].args.length := by decide) :=
  (rf 29).actions[0].args[i].inst σ

theorem authInit (valid : Valid s ex) (agree : Agreement s ex)
    (finish : ex.trace.actionOccursAt ⟨"InitiatorFinishedSecPairing",false,
      [cls a,cls b,cls c,cls d,cls p,cls q,cls k,cls z]⟩ t) :
    ∃ ni : M, ni.Built reference.sig ∧ ∃ nr : M, nr.Built reference.sig ∧
    ∃ ri : M, ri.Built reference.sig ∧ ∃ rr : M, rr.Built reference.sig ∧
    ∃ ei : M, ei.Built reference.sig ∧ ∃ er : M, er.Built reference.sig ∧
    ∃ t', ex.trace.actionOccursAt ⟨"RespDoneDHKeyCheck",false,
      [cls c,cls d,cls a,cls b,cls q,cls p,cls k,cls nr,cls ni,cls rr,cls ri,cls er,cls ei]⟩ t' := by
  obtain ⟨ep,found,σ,i,fire,_,same⟩ := Execution.fired_of_action (T := s.theory) valid finish
  have only : s.theory.emitters "InitiatorFinishedSecPairing" = [(rf 30,(rf 30).actions[0])] := by
    cases s <;> rfl
  change ep ∈ s.theory.emitters "InitiatorFinishedSecPairing" at found
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j,τ,peer,agree⟩ := bothChecks valid agree fire
  have heads : header τ = [cls a,cls b,cls c,cls d,cls p,cls q,cls k] :=
    agree.symm.trans (congrArg (fun f : Row => f.args.take 7) same)
  simp only [header,List.cons.injEq] at heads
  have ok (i : Nat) (h : i < (rf 29).actions[0].args.length)
      (good : (rf 29).actions[0].args[i].declared reference.sig = true) :
      (proofArg τ i h).Built reference.sig :=
    reference.built_term (.of_not_nat rfl) peer.sorted (rf 29).actions[0].args[i] good
  refine ⟨_,ok 8 (by decide) (by decide +kernel),_,ok 7 (by decide) (by decide +kernel),
    _,ok 10 (by decide) (by decide +kernel),_,ok 9 (by decide) (by decide +kernel),
    _,ok 12 (by decide) (by decide +kernel),_,ok 11 (by decide) (by decide +kernel),
    ((j+1 : Nat) : Rat),?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := heads
  rw [← h1,← h2,← h3,← h4,← h5,← h6,← h7]
  exact (peer.firingAt valid).action (rf 29).actions[0] (.head _)

theorem authResp (valid : Valid s ex) (agree : Agreement s ex)
    (finish : ex.trace.actionOccursAt ⟨"ResponderFinishedSecPairing",false,
      [cls c,cls d,cls a,cls b,cls q,cls p,cls k,cls z]⟩ t) :
    ∃ t', ex.trace.actionOccursAt ⟨"InitiatorFinishedSecPairing",false,
      [cls a,cls b,cls c,cls d,cls p,cls q,cls k,cls z]⟩ t' := by
  obtain ⟨ep,found,σ,i,fire,_,same⟩ := Execution.fired_of_action (T := s.theory) valid finish
  have only : s.theory.emitters "ResponderFinishedSecPairing" = [(rf 31,(rf 31).actions[0])] := by
    cases s <;> rfl
  change ep ∈ s.theory.emitters "ResponderFinishedSecPairing" at found
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j,τ,peer,agree,keyEq⟩ := bothFinishes valid agree fire
  have heads : reverseHeader τ = [cls c,cls d,cls a,cls b,cls q,cls p,cls k] :=
    (headerReverse.mp agree).symm.trans (congrArg (fun f : Row => f.args.take 7) same)
  have last : cls (keyI τ) = cls z :=
    keyEq.symm.trans (Option.some.inj (congrArg (fun f : Row => f.args[7]?) same))
  simp only [reverseHeader,List.cons.injEq] at heads
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := heads
  rw [← h1,← h2,← h3,← h4,← h5,← h6,← h7,← last]
  exact ⟨_,(peer.firingAt valid).action (rf 30).actions[0] (.head _)⟩

end
end Bluetooth.Contents
