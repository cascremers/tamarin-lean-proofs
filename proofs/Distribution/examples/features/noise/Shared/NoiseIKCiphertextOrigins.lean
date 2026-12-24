import Distribution.examples.features.noise.Shared.NoiseIKKeyStages
import Distribution.examples.features.noise.Shared.NoiseIKPayloadFlow
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace secrecy_2_IK.Security
open Tamarin.Semantics ConstructorOccurrence
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def cipher : Pattern := {
  name := "aead", retained := some (.arg 3)
  views := fun f => if f.text = "decrypt" then some (.project true (.arg 2)) else none }

private theorem cipherSound (g : Guard E) : (model cipher g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private def network : Exposure.Columns :=
  [("Fr",[0]),("Send",[0]),("Recv",[0]),("In",[0]),("Out",[0]),("K",[0]),
   ("Handshake_Snd_1",[1]),("Handshake_Snd_2",[1]),("I_Snd",[1,2]),("R_Snd",[1,2]),
   ("SessionId",[1]),("HandshakeState_Initiator_2",[1]),("HandshakeState_Responder_2",[1])]

private def sites (t : TheoryTerm) := (encode cipher t).fields.filterMap fun
  | .application args => some args
  | _ => none

private abbrev firstStatic := (sites R[1].conclusions[2].args[0])[0]'(by decide +kernel)
private abbrev firstPayload := (sites R[1].conclusions[2].args[0])[1]'(by decide +kernel)
private abbrev response := (sites R[6].conclusions[2].args[0])[0]'(by decide +kernel)
private abbrev transportI := (sites R[10].conclusions[0].args[0])[0]'(by decide +kernel)
private abbrev transportR := (sites R[11].conclusions[0].args[0])[0]'(by decide +kernel)
private abbrev publicAppArgs := (sites R[42].conclusions[0].args[0])[0]'(by decide +kernel)
private abbrev received := (sites R[2].premises[1].args[0])[0]'(by decide +kernel)

abbrev transcriptHash (a b : M) : M := .app "h" [tuple a b]

/-- With a protected receive key, only a responder's second handshake
message can supply the accepted ciphertext and its payload. -/
theorem receivedTranscript {ex i σ} (valid : Valid ex) (accept : Fire ex i R[2] σ) (hiddenKey : hidden ex (initiatorKey σ)) :
    ∃ packet : Packet ex, cls (responderKey packet.subst) = cls (initiatorKey σ) ∧ cls packet.payload = cls (V σ "payload") ∧
      cls (transcriptHash (V packet.subst "hash") (share (F packet.subst "e0"))) =
      cls (transcriptHash (V σ "hash") (share (V σ "re0"))) := by
  let wanted := received.map (fun x => cls (x.inst σ))
  let guard := exactArgs wanted
  have dirty := dirtyAt (cipherSound guard) network (σ := σ) (p := R[2].premises[1])
    (t := R[2].premises[1].args[0]) (args := received) (by decide +kernel) (by decide +kernel)
    (by classical exact decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,_,made,hit⟩ := earlier cipher guard (cipherSound guard) network valid accept R[2].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [(R[1],.application firstStatic),(R[1],.application firstPayload),(R[6],.application response),
    (R[10],.application transportI),(R[11],.application transportR),(R[42],.application publicAppArgs)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "ck")) + 1 = keyDepth (cls (initiatorKey σ)) at key
    rw [firstChainDepth valid made,secondKeyDepth valid accept] at key
    contradiction
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "ck")) + 1 + 1 = keyDepth (cls (initiatorKey σ)) at key
    rw [firstChainDepth valid made,secondKeyDepth valid accept] at key
    contradiction
  · have eq := arguments_of_hit hit
    exact ⟨⟨j,τ,made⟩,(List.cons.inj eq).1,Option.some.inj (congrArg (fun xs : List C => xs[3]?) eq),
      Option.some.inj (congrArg (fun xs : List C => xs[2]?) eq)⟩
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "ki2r")) = keyDepth (cls (initiatorKey σ)) at key
    rw [transportInitiatorDepth valid made,secondKeyDepth valid accept] at key
    contradiction
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "kr2i")) = keyDepth (cls (initiatorKey σ)) at key
    rw [transportResponderDepth valid made,secondKeyDepth valid accept] at key
    contradiction
  · have eq := (List.cons.inj (arguments_of_hit hit)).1
    have publicKey := premisePublic valid made R[42].premises[0] (.head _) (initiatorKey σ) rfl (congrArg some eq)
    exact False.elim (Bool.noConfusion (hiddenKey.symm.trans (publicKey []).2))

theorem receivedPacket {ex i σ} (valid : Valid ex) (accept : Fire ex i R[2] σ) (hiddenKey : hidden ex (initiatorKey σ)) :
    ∃ packet : Packet ex, cls (responderKey packet.subst) = cls (initiatorKey σ) ∧ cls packet.payload = cls (V σ "payload") := by
  obtain ⟨packet,key,data,_⟩ := receivedTranscript valid accept hiddenKey
  exact ⟨packet,key,data⟩


private abbrev receivedStatic := (sites R[5].premises[1].args[0])[0]'(by decide +kernel)
private abbrev receivedFirst := (sites R[5].premises[1].args[0])[1]'(by decide +kernel)

abbrev sentStaticBox (σ : GS) : M := .app "aead" (firstStatic.map (·.inst σ))
abbrev recvStaticBox (σ : GS) : M := .app "aead" (receivedStatic.map (·.inst σ))

theorem sameStaticShare {τ σ : GS} (eq : cls (sentStaticBox τ) = cls (recvStaticBox σ)) :
    cls (share (F τ "s")) = cls (share (V σ "rs4")) := by
  have fields := application_fields cipher (firstStatic.map (fun x : TheoryTerm => x.inst τ)) (receivedStatic.map (fun x : TheoryTerm => x.inst σ)) (cipherSound _) eq
  exact Option.some.inj (congrArg (fun xs : List C => xs[3]?) fields)

/-- A guarded first-flight payload authenticates its associated data,
including the ephemeral share and the ciphertext carrying the static share. -/
theorem receivedFirstTranscript {ex i σ} (valid : Valid ex) (recv : Fire ex i R[5] σ) (hiddenKey : hidden ex (firstReceiveKey σ)) :
    ∃ j τ, Fire ex j R[1] τ ∧
      cls (transcriptHash (transcriptHash (V τ "hash") (share (F τ "e0"))) (sentStaticBox τ)) =
      cls (transcriptHash (transcriptHash (V σ "hash") (share (V σ "re0"))) (recvStaticBox σ)) := by
  let wanted := receivedFirst.map (fun x => cls (x.inst σ))
  let guard := exactArgs wanted
  have dirty := dirtyAt (cipherSound guard) network (σ := σ) (p := R[5].premises[1])
    (t := R[5].premises[1].args[0]) (args := receivedFirst) (by decide +kernel) (by decide +kernel)
    (by classical exact decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,_,made,hit⟩ := earlier cipher guard (cipherSound guard) network valid recv R[5].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [(R[1],.application firstStatic),(R[1],.application firstPayload),(R[6],.application response),
    (R[10],.application transportI),(R[11],.application transportR),(R[42],.application publicAppArgs)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have depth : keyDepth (cls (firstReceiveKey σ)) = 2 := by
    change keyDepth (cls (V σ "ck")) + 1 + 1 = 2
    rw [responderFirstChainDepth valid recv]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "ck")) + 1 = keyDepth (cls (firstReceiveKey σ)) at key
    rw [firstChainDepth valid made,depth] at key
    contradiction
  · exact ⟨j,τ,made,Option.some.inj (congrArg (fun xs : List C => xs[2]?) (arguments_of_hit hit))⟩
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (responderKey τ)) = keyDepth (cls (firstReceiveKey σ)) at key
    rw [responderKeyDepth valid made,depth] at key
    contradiction
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "ki2r")) = keyDepth (cls (firstReceiveKey σ)) at key
    rw [transportInitiatorDepth valid made,depth] at key
    contradiction
  · have key := congrArg keyDepth (List.cons.inj (arguments_of_hit hit)).1
    change keyDepth (cls (V τ "kr2i")) = keyDepth (cls (firstReceiveKey σ)) at key
    rw [transportResponderDepth valid made,depth] at key
    contradiction
  · have eq := (List.cons.inj (arguments_of_hit hit)).1
    have publicKey := premisePublic valid made R[42].premises[0] (.head _) (firstReceiveKey σ) rfl (congrArg some eq)
    exact False.elim (Bool.noConfusion (hiddenKey.symm.trans (publicKey []).2))

end secrecy_2_IK.Security
