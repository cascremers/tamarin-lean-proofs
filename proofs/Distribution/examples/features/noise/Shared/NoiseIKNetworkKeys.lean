import Distribution.examples.features.noise.Shared.NoiseIKKeyRegistration
import TamarinDyLean.ProtocolProofs.NamedInvariant

namespace secrecy_2_IK.Security
open Tamarin.Semantics DHObservation
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem publicOperationIK (f : FunctionSymbolName) (xs : List View) (all : ∀ x ∈ xs, Public x) : Public (keyOp f xs) := by
  unfold keyOp
  split
  all_goals first | exact derivePublic (all _ (by simp)) | exact all _ (by simp) | exact publicOperation _ _ all

theorem publicApp {ex : Exe} (f : FunctionSymbolName) (xs : List M) (pre : ∀ x ∈ xs, networkPublic ex x) :
    networkPublic ex (.app f xs) := by
  change Public (keyOp f ((algebra (selected ex)).evalList xs))
  rw [EquationModel.evalList_eq_map]
  apply publicOperationIK
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact pre x hx

private def publicRows := ["In","Out","K","Send","Recv","Handshake_Snd_1","Handshake_Snd_2","I_Snd","R_Snd",
  "SessionId","HandshakeState_Initiator_2","HandshakeState_Responder_2"]

private def publicFact (ex : Exe) (f : GFact FV PV E) : Prop :=
  let v (k : Nat) := Public (view ex (f.args[k]?.getD (cls (pub ""))))
  match f.name with
  | "In" | "Out" | "K" | "Send" | "Recv" => v 0
  | "I_Snd" | "R_Snd" => v 1 ∧ v 2
  | _ => v 1

private abbrev publicTracked (ex : Exe) (f : GFact FV PV E) := f.name ∈ publicRows → publicFact ex f

private theorem networkStep {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (member : r ∈ allRules)
    (pre : ∀ p ∈ r.premises, publicTracked ex (p.inst E σ))
    (p : Fact TheoryTerm) (mem : p ∈ r.conclusions ++ r.actions) : publicTracked ex (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ T.namedOutputs publicRows := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[1],R[1].conclusions[2]),(R[2],R[2].conclusions[1]),(R[3],R[3].conclusions[1]),
    (R[6],R[6].conclusions[1]),(R[6],R[6].conclusions[2]),(R[7],R[7].conclusions[1]),
    (R[10],R[10].conclusions[0]),(R[11],R[11].conclusions[0]),(R[12],R[12].conclusions[0]),
    (R[13],R[13].conclusions[0]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[1]),
    (R[16],R[16].conclusions[0]),(R[17],R[17].conclusions[1]),(R[18],R[18].conclusions[0]),
    (R[20],R[20].conclusions[1]),(R[22],R[22].conclusions[1]),(R[26],R[26].conclusions[1]),
    (R[28],R[28].conclusions[1]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),
    (R[30],R[30].actions[0]),(R[31],R[31].conclusions[0]),(R[32],R[32].conclusions[0]),
    (R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0]),(R[35],R[35].conclusions[0]),
    (R[36],R[36].conclusions[0]),(R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),
    (R[39],R[39].conclusions[0]),(R[40],R[40].conclusions[0]),(R[41],R[41].conclusions[0]),
    (R[42],R[42].conclusions[0]),(R[43],R[43].conclusions[0]),(R[44],R[44].conclusions[0]),
    (R[45],R[45].conclusions[0]),(R[46],R[46].conclusions[0]),(R[47],R[47].conclusions[0]),
    (R[48],R[48].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · have payload := pre R[1].premises[1] (List.getElem_mem ..) (by change "Handshake_Snd_1" ∈ publicRows; decide +kernel)
    obtain ⟨n,value⟩ := fire.sorted ⟨"e0",.fresh⟩
    obtain ⟨m,static⟩ := fire.sorted ⟨"s",.fresh⟩
    exact pairPublic (shareIsPublic ex n value) (pairPublic (shareIsPublic ex m static) payload)
  · exact zeroPublic
  · exact pre R[3].premises[0] (List.getElem_mem ..) (by change "HandshakeState_Initiator_2" ∈ publicRows; decide +kernel)
  · exact zeroPublic
  · have payload := pre R[6].premises[1] (List.getElem_mem ..) (by change "Handshake_Snd_2" ∈ publicRows; decide +kernel)
    obtain ⟨n,value⟩ := fire.sorted ⟨"e0",.fresh⟩
    exact pairPublic (shareIsPublic ex n value) payload
  · exact pre R[7].premises[0] (List.getElem_mem ..) (by change "HandshakeState_Responder_2" ∈ publicRows; decide +kernel)
  · have inputs := pre R[10].premises[0] (List.getElem_mem ..) (by change "I_Snd" ∈ publicRows; decide +kernel)
    exact pairPublic inputs.1 inputs.2
  · have inputs := pre R[11].premises[0] (List.getElem_mem ..) (by change "R_Snd" ∈ publicRows; decide +kernel)
    exact pairPublic inputs.1 inputs.2
  · exact pre R[12].premises[0] (List.getElem_mem ..) (by change "Send" ∈ publicRows; decide +kernel)
  · exact pre R[13].premises[0] (List.getElem_mem ..) (by change "In" ∈ publicRows; decide +kernel)
  · exact pre R[14].premises[0] (List.getElem_mem ..) (by change "SessionId" ∈ publicRows; decide +kernel)
  · obtain ⟨n,value⟩ := fire.sorted ⟨"key",.fresh⟩
    exact shareIsPublic ex n value
  · have key := fromStatic valid fire R[16].premises[0] (.head _) (F σ "s") rfl rfl
    apply disclosedPublic valid key
    rw [← shareClass]
    exact ⟨_,(fire.firingAt valid).action R[16].actions[0] (.head _)⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"e",.fresh⟩
    exact shareIsPublic ex n value
  · have key := fromEphemeral valid fire R[18].premises[0] (.head _) (F σ "e") (Or.inr rfl) rfl
    apply disclosedPublic valid key
    rw [← shareClass]
    exact ⟨_,(fire.firingAt valid).action R[18].actions[0] (.head _)⟩
  · exact pre R[20].premises[1] (List.getElem_mem ..) (by change "In" ∈ publicRows; decide +kernel)
  · have payload := pre R[22].premises[2] (List.getElem_mem ..) (by change "In" ∈ publicRows; decide +kernel)
    exact ⟨namePublic,payload⟩
  · exact otherFresh valid fire ⟨"msg",.msg⟩ (by decide +kernel) (by decide +kernel)
  · have payload := pre R[28].premises[1] (List.getElem_mem ..) (by change "In" ∈ publicRows; decide +kernel)
    exact ⟨namePublic,payload⟩
  · exact pre R[29].premises[0] (List.getElem_mem ..) (by change "Out" ∈ publicRows; decide +kernel)
  · exact pre R[30].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
  · exact pre R[30].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
  · exact otherFresh valid fire ⟨"x",.fresh⟩ (by decide +kernel) (by decide +kernel)
  · obtain ⟨n,value⟩ := fire.sorted ⟨"x",.pub⟩
    change networkPublic ex (σ ⟨"x",.pub⟩)
    rw [value]; exact namePublic
  · have h0 := pre R[33].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[33].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "pair" [(V σ "x1"),(V σ "x2")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  · have h0 := pre R[34].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "fst" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[35].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "snd" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[36].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "h" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[37].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[37].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "exp" [(V σ "x1"),(V σ "x2")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  · have h0 := pre R[38].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[38].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "mult" [(V σ "x1"),(V σ "x2")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  · have h0 := pre R[39].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "inv" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · exact zeroPublic
  · exact zeroPublic
  · have h0 := pre R[42].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[42].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h2 := pre R[42].premises[2] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h3 := pre R[42].premises[3] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "aead" [(V σ "x1"),(V σ "x2"),(V σ "x3"),(V σ "x4")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · have h0 := pre R[43].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "kdf1" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[44].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "kdf2" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[45].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "kdf3" [(V σ "x1")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain rfl := hx; exact h0
  · have h0 := pre R[46].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[46].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h2 := pre R[46].premises[2] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "decrypt" [(V σ "x1"),(V σ "x2"),(V σ "x3")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · have h0 := pre R[47].premises[0] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h1 := pre R[47].premises[1] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h2 := pre R[47].premises[2] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    have h3 := pre R[47].premises[3] (List.getElem_mem ..) (by change "K" ∈ publicRows; decide +kernel)
    apply publicApp "verify_u" [(V σ "x1"),(V σ "x2"),(V σ "x3"),(V σ "x4")]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exact zeroPublic

theorem knowsPublic {ex : Exe} (valid : Valid ex) {m : M} {i} (known : ex.trace.actionOccursAt (row "K" [cls m]) i) :
    networkPublic ex m := by
  have h := Execution.valid_action_invariant valid (publicTracked ex) (fun f => networkStep valid f) known
    (by change "K" ∈ publicRows; decide +kernel)
  exact h

theorem premisePublic {ex i r σ} (valid : Valid ex) (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (m : M) (name : p.name = "K") (arg : (p.inst E σ).args[0]? = some (cls m)) : networkPublic ex m := by
  have h := Execution.Fired.premise_invariant valid (publicTracked ex) (fun fire => networkStep valid fire) f p mem
    (by change p.name ∈ publicRows; rw [name]; decide +kernel)
  unfold publicFact at h
  rw [show (p.inst E σ).name = "K" from name] at h
  simpa only [arg,Option.getD_some] using h

end secrecy_2_IK.Security
