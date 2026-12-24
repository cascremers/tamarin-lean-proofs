import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardLocalReceipt
import TamarinDyLean.ProtocolProofs.LinearStages

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev fieldNonce (n : Nat) (u : C) (args : List C) := args[n]? = some u
noncomputable abbrev nestedNonce (n : Nat) (u : C) (args : List C) := (args[n]?.map termNonce) = some u

private theorem nonceInFields (a b c d e f g h i : M) :
    termNonce (cls (tuple a (tuple b (tuple c (tuple d (tuple e (tuple f (tuple g (tuple h i))))))))) = cls g := by
  simp only [termNonce,tuple,binClass,firstPair,restPair]

/-- Each fresh relay challenge follows a single linear terminal state through
record authentication, cryptogram processing, and the final commit. -/
theorem oneLocalTerminal {ex : Exe} (valid : Valid ex) (u : C) :
    LinearStages.Single ex R[32].premises[0].name (nestedNonce 3 u) := by
  have challenge : LinearStages.Single ex "Terminal_Sent_ERRD_C8" (fieldNonce 7 u) := by
    apply LinearStages.transfer valid (LinearStages.fresh valid cleanFresh u)
    intro ep mem i σ _ key
    change ep ∈ [(R[17],R[17].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by decide +kernel,R[17].premises[1],by decide +kernel,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj key)⟩
  have readRecord : LinearStages.Single ex "Terminal_Sent_ReadRecord_C8" (fieldNonce 7 u) := by
    apply LinearStages.transfer valid challenge
    intro ep mem i σ _ key
    change ep ∈ [(R[19],R[19].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by decide +kernel,R[19].premises[0],.head _,rfl,rfl,key⟩
  have ready : LinearStages.Single ex "Terminal_Ready_For_Cryptogram_C8" (fieldNonce 6 u) := by
    apply LinearStages.transfer valid readRecord
    intro ep mem i σ _ key
    change ep ∈ [(R[21],R[21].conclusions[0]),(R[22],R[22].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide +kernel,R[21].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[22].premises[0],.head _,rfl,rfl,key⟩
  have requested : LinearStages.Single ex "Terminal_Sent_GenerateAC_C8" (nestedNonce 4 u) := by
    apply LinearStages.transfer valid ready
    intro ep mem i σ _ key
    change ep ∈ [(R[23],R[23].conclusions[1])] at mem
    obtain rfl := List.mem_singleton.mp mem
    change some (termNonce (cls (R[23].conclusions[1].args[4].inst σ))) = some u at key
    rw [show termNonce (cls (R[23].conclusions[1].args[4].inst σ)) = cls (V σ "UN") from nonceInFields ..] at key
    exact ⟨by decide +kernel,R[23].premises[0],.head _,rfl,rfl,key⟩
  have response : LinearStages.Single ex "Terminal_Ready_For_CVM_C8" (nestedNonce 3 u) := by
    apply LinearStages.transfer valid requested
    intro ep mem i σ _ key
    change ep ∈ [(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide +kernel,R[26].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[27].premises[0],.head _,rfl,rfl,key⟩
  have processed : LinearStages.Single ex "Terminal_Processed_CVM_C8" (nestedNonce 3 u) := by
    apply LinearStages.transfer valid response
    intro ep mem i σ _ key
    change ep ∈ [(R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0])] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨by decide +kernel,R[28].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[29].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[30].premises[0],.head _,rfl,rfl,key⟩
  apply LinearStages.transfer valid processed
  intro ep mem i σ _ key
  change ep ∈ [(R[31],R[31].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨by decide +kernel,R[31].premises[0],.head _,rfl,rfl,key⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
