import Distribution.examples.features.noise.Shared.NoiseIKHandshakeKeys

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private abbrev Shape := List Bool → Nat
private def count (k : Nat) : Shape
  | [] => k
  | _ => 0
private def shapeOp (f : FunctionSymbolName) (xs : List Shape) : Shape :=
  match f.text,xs with
  | "kdf1",[k] | "kdf2",[k] => count (k [false] + 1)
  | "pair",[a,b] => fun | [] => 0 | false::p => a p | true::p => b p
  | "fst",[a] => fun p => a (false::p)
  | "snd",[a] => fun p => a (true::p)
  | "aead",[_,_,_,x] | "decrypt",[_,_,x] | "exp",[x,_] | "inv",[x] => x
  | "mult",[a,b] => fun p => a p ^^^ b p
  | _,_ => fun _ => 0

private def shapeModel : EquationModel FV PV Shape := ⟨fun _ _ => 0,fun _ _ => 0,shapeOp⟩
private theorem shapeSound : shapeModel.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; exact (Nat.xor_assoc ..).symm
    | funext p; exact Nat.xor_comm ..
    | funext p; exact Nat.xor_zero ..
    | funext p; exact Nat.xor_self ..

abbrev keyDepth (q : C) := shapeModel.onClass shapeSound q []

theorem firstChainDepth {ex i σ} (valid : Valid ex) (first : Fire ex i R[1] σ) :
    keyDepth (cls (V σ "ck")) = 0 := by
  obtain ⟨ep,he,τ,_,_,_,eq⟩ := first.origin valid R[1].premises[0] (.head _)
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact congrArg keyDepth (Option.some.inj (col eq 2)).symm

theorem secondKeyDepth {ex i σ} (valid : Valid ex) (second : Fire ex i R[2] σ) :
    keyDepth (cls (initiatorKey σ)) = 4 := by
  obtain ⟨ep,he,τ,_,_,first,eq⟩ := second.origin valid R[2].premises[0] (.head _)
  change ep ∈ [(R[1],R[1].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have two := congrArg keyDepth (Option.some.inj (col eq 2)).symm
  change keyDepth (cls (V σ "ck")) = keyDepth (cls (V τ "ck")) + 1 + 1 at two
  change keyDepth (cls (V σ "ck")) + 1 + 1 = 4
  rw [two,firstChainDepth valid first]

theorem transportInitiatorDepth {ex i σ} (valid : Valid ex) (send : Fire ex i R[10] σ) :
    keyDepth (cls (V σ "ki2r")) = 1 := by
  obtain ⟨ep,he,τ,_,_,transport,eq⟩ := send.origin valid R[10].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have key := congrArg keyDepth (Option.some.inj (col eq 1)).symm
  obtain ⟨ep,he,_,_,_,_,chain⟩ := transport.origin valid R[3].premises[0] (.head _)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have child := congrArg (fun q => shapeModel.onClass shapeSound q [false]) (Option.some.inj (col chain 2)).symm
  exact key.trans (congrArg (· + 1) child)

theorem transportResponderDepth {ex i σ} (valid : Valid ex) (send : Fire ex i R[11] σ) :
    keyDepth (cls (V σ "kr2i")) = 1 := by
  obtain ⟨ep,he,τ,_,_,transport,eq⟩ := send.origin valid R[11].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have key := congrArg keyDepth (Option.some.inj (col eq 2)).symm
  obtain ⟨ep,he,_,_,_,_,chain⟩ := transport.origin valid R[7].premises[0] (.head _)
  change ep ∈ [(R[6],R[6].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have child := congrArg (fun q => shapeModel.onClass shapeSound q [false]) (Option.some.inj (col chain 2)).symm
  exact key.trans (congrArg (· + 1) child)


theorem responderFirstChainDepth {ex i σ} (valid : Valid ex) (recv : Fire ex i R[5] σ) :
    keyDepth (cls (V σ "ck")) = 0 := by
  obtain ⟨ep,found,_,_,_,_,eq⟩ := recv.origin valid R[5].premises[0] (.head _)
  change ep ∈ [(R[4],R[4].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  exact congrArg keyDepth (Option.some.inj (col eq 2)).symm

theorem responderKeyDepth {ex i σ} (valid : Valid ex) (resp : Fire ex i R[6] σ) :
    keyDepth (cls (responderKey σ)) = 4 := by
  obtain ⟨ep,found,τ,_,_,recv,eq⟩ := resp.origin valid R[6].premises[0] (.head _)
  change ep ∈ [(R[5],R[5].conclusions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  have two := congrArg keyDepth (Option.some.inj (col eq 2)).symm
  change keyDepth (cls (V σ "ck")) = keyDepth (cls (V τ "ck")) + 1 + 1 at two
  change keyDepth (cls (V σ "ck")) + 1 + 1 = 4
  rw [two,responderFirstChainDepth valid recv]

end secrecy_2_IK.Security
