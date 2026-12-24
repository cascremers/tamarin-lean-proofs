import Distribution.examples.features.noise.Shared.NoiseIKProtectedPayload

namespace secrecy_2_IK.Security
open Tamarin.Semantics SealedExposure
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem clearPair {ex tag} {a b : M} (x : Clear ex tag (cls a)) (y : Clear ex tag (cls b)) :
    Clear ex tag (cls (tuple a b)) := by
  funext p
  cases p with
  | nil => rfl
  | cons side rest => cases side <;> first | exact congrFun x rest | exact congrFun y rest

private theorem clearMul {ex tag} {a b : M} (x : Clear ex tag (cls a)) (y : Clear ex tag (cls b)) :
    Clear ex tag (cls (.app "mult" [a,b])) := by
  funext p
  change xor (unsealed ex tag (cls a) p) (unsealed ex tag (cls b) p) = false
  rw [x,y]; rfl

private theorem otherPayload {ex i r σ tag} (valid : Valid ex) (alloc : Execution.AllocatedWith ex "Handshake_Snd_2" (cls (.fresh tag)))
    (f : Fire ex i r σ) (v : Var) (prem : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (other : r.conclusions.all (·.name != "Handshake_Snd_2") = true) : Clear ex tag (cls (σ v)) := by
  obtain ⟨n,value⟩ := f.freshClass valid cleanFresh v prem
  change cls (σ v) = cls (.fresh n) at value
  rw [value]
  apply freshClear
  rintro rfl
  have used : row "Fr" [cls (σ v)] ∈ (r.inst E σ).premises := List.mem_map_of_mem (f := Fact.inst E σ) prem
  obtain ⟨p,hp,name⟩ := (f.allocatedWith_iff valid cleanFresh (value ▸ used) _).mp alloc
  exact bne_iff_ne.mp (List.all_eq_true.mp other p hp) name

private theorem issuedClear {ex e x tag} (valid : Valid ex) (alloc : Execution.AllocatedWith ex "Handshake_Snd_2" (cls (.fresh tag)))
    (key : Issued ex e x) : Clear ex tag x := by
  cases key with
  | static f => exact otherPayload valid alloc f ⟨"key",.fresh⟩ (by decide +kernel) (by decide +kernel)
  | ephemeral f => exact otherPayload valid alloc f ⟨"e",.fresh⟩ (by decide +kernel) (by decide +kernel)

private theorem responseClear {ex tag} (valid : Valid ex) (target other : Packet ex)
    (value : cls target.payload = cls (.fresh tag)) (secret : hidden ex (responderKey target.subst)) :
    hidden ex (responderKey other.subst) ∨ Clear ex tag (cls other.payload) := by
  classical
  by_cases same : cls target.payload = cls other.payload
  · have eq := Packet.sameKey valid target other same
    left
    change DHObservation.marked (view ex (cls (responderKey other.subst))) = true
    rw [← eq]; exact secret
  · obtain ⟨n,eq,_⟩ := other.created valid
    right
    rw [eq]; exact freshClear (fun h => same (value.trans (h ▸ eq.symm)))

private def monitored := ["In","Out","K","Send","Recv","Handshake_Snd_1","I_Snd","R_Snd","SessionId",
  "HandshakeState_Initiator_2","HandshakeState_Responder_2"]

private def clearFact (ex : Exe) (tag : FV) (f : GFact FV PV E) : Prop :=
  let v (k : Nat) := Clear ex tag (f.args[k]?.getD (cls (pub "")))
  match f.name with
  | "In" | "Out" | "K" | "Send" | "Recv" => v 0
  | "I_Snd" | "R_Snd" => v 1 ∧ v 2
  | _ => v 1

private abbrev tracked (ex : Exe) (tag : FV) (f : GFact FV PV E) := f.name ∈ monitored → clearFact ex tag f

private theorem step {ex i r σ tag} (valid : Valid ex) (target : Packet ex) (value : cls target.payload = cls (.fresh tag))
    (alloc : Execution.AllocatedWith ex "Handshake_Snd_2" (cls (.fresh tag))) (secret : hidden ex (responderKey target.subst))
    (fire : Fire ex i r σ) (member : r ∈ allRules) (pre : ∀ p ∈ r.premises, tracked ex tag (p.inst E σ))
    (p : Fact TheoryTerm) (mem : p ∈ r.conclusions ++ r.actions) : tracked ex tag (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ T.namedOutputs monitored := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[1],R[1].conclusions[2]),(R[2],R[2].conclusions[1]),(R[3],R[3].conclusions[1]),
    (R[6],R[6].conclusions[1]),(R[6],R[6].conclusions[2]),(R[7],R[7].conclusions[1]),
    (R[10],R[10].conclusions[0]),(R[11],R[11].conclusions[0]),(R[12],R[12].conclusions[0]),
    (R[13],R[13].conclusions[0]),(R[14],R[14].conclusions[0]),(R[15],R[15].conclusions[1]),
    (R[16],R[16].conclusions[0]),(R[17],R[17].conclusions[1]),(R[18],R[18].conclusions[0]),
    (R[20],R[20].conclusions[1]),(R[22],R[22].conclusions[1]),(R[28],R[28].conclusions[1]),
    (R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),(R[30],R[30].actions[0]),
    (R[31],R[31].conclusions[0]),(R[32],R[32].conclusions[0]),(R[33],R[33].conclusions[0]),
    (R[34],R[34].conclusions[0]),(R[35],R[35].conclusions[0]),(R[36],R[36].conclusions[0]),
    (R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0]),
    (R[40],R[40].conclusions[0]),(R[41],R[41].conclusions[0]),(R[42],R[42].conclusions[0]),
    (R[43],R[43].conclusions[0]),(R[44],R[44].conclusions[0]),(R[45],R[45].conclusions[0]),
    (R[46],R[46].conclusions[0]),(R[47],R[47].conclusions[0]),(R[48],R[48].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · have input := pre R[1].premises[1] (List.getElem_mem ..) (by change "Handshake_Snd_1" ∈ monitored; decide +kernel)
    exact clearPair rfl (clearPair (ciphertextClear _ _ _ _ (Or.inr rfl)) (ciphertextClear _ _ _ _ (Or.inr input)))
  · rfl
  · exact pre R[3].premises[0] (List.getElem_mem ..) (by change "HandshakeState_Initiator_2" ∈ monitored; decide +kernel)
  · rfl
  · exact clearPair rfl (ciphertextClear _ _ _ _ (responseClear valid target ⟨i,σ,fire⟩ value secret))
  · exact pre R[7].premises[0] (List.getElem_mem ..) (by change "HandshakeState_Responder_2" ∈ monitored; decide +kernel)
  · have input := pre R[10].premises[0] (List.getElem_mem ..) (by change "I_Snd" ∈ monitored; decide +kernel)
    exact clearPair input.1 (ciphertextClear _ _ _ _ (Or.inr input.2))
  · have input := pre R[11].premises[0] (List.getElem_mem ..) (by change "R_Snd" ∈ monitored; decide +kernel)
    exact clearPair input.1 (ciphertextClear _ _ _ _ (Or.inr input.2))
  · exact pre R[12].premises[0] (List.getElem_mem ..) (by change "Send" ∈ monitored; decide +kernel)
  · exact pre R[13].premises[0] (List.getElem_mem ..) (by change "In" ∈ monitored; decide +kernel)
  · exact pre R[14].premises[0] (List.getElem_mem ..) (by change "SessionId" ∈ monitored; decide +kernel)
  · rfl
  · exact issuedClear valid alloc (fromStatic valid fire R[16].premises[0] (.head _) (F σ "s") rfl rfl)
  · rfl
  · exact issuedClear valid alloc (fromEphemeral valid fire R[18].premises[0] (.head _) (F σ "e") (Or.inr rfl) rfl)
  · exact pre R[20].premises[1] (List.getElem_mem ..) (by change "In" ∈ monitored; decide +kernel)
  · have input := pre R[22].premises[2] (List.getElem_mem ..) (by change "In" ∈ monitored; decide +kernel)
    exact ⟨rfl,input⟩
  · have input := pre R[28].premises[1] (List.getElem_mem ..) (by change "In" ∈ monitored; decide +kernel)
    exact ⟨rfl,input⟩
  · exact pre R[29].premises[0] (List.getElem_mem ..) (by change "Out" ∈ monitored; decide +kernel)
  · exact pre R[30].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
  · exact pre R[30].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
  · exact otherPayload valid alloc fire ⟨"x",.fresh⟩ (.head _) (by decide +kernel)
  · obtain ⟨n,h⟩ := fire.sorted ⟨"x",.pub⟩
    change Clear ex tag (cls (σ ⟨"x",.pub⟩)); rw [h]; rfl
  · have a := pre R[33].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    have b := pre R[33].premises[1] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    exact clearPair a b
  · have a := pre R[34].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    funext p; exact congrFun a (false :: p)
  · have a := pre R[35].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    funext p; exact congrFun a (true :: p)
  · rfl
  · exact pre R[37].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
  · have a := pre R[38].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    have b := pre R[38].premises[1] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    exact clearMul a b
  · exact pre R[39].premises[0] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
  · rfl
  · rfl
  · have m := pre R[42].premises[3] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    exact ciphertextClear _ _ _ _ (Or.inr m)
  · rfl
  · rfl
  · rfl
  · have c := pre R[46].premises[2] (List.getElem_mem ..) (by change "K" ∈ monitored; decide +kernel)
    exact decryptClear _ _ _ (premisePublic valid fire R[46].premises[0] (.head _) (V σ "x1") rfl rfl) c
  · rfl
  · rfl

theorem payloadSecret {ex : Exe} (valid : Valid ex) (target : Packet ex) (key : hidden ex (responderKey target.subst)) :
    ¬ Seen ex "K" (cls target.payload) := by
  obtain ⟨tag,h,allocated⟩ := target.created valid
  rintro ⟨t,kt⟩
  have safe := Execution.valid_action_invariant valid (tracked ex tag) (fun f => step valid target h allocated key f) kt
    (by change "K" ∈ monitored; decide +kernel)
  change Clear ex tag (cls target.payload) at safe
  rw [h] at safe
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans (congrFun safe []))

end secrecy_2_IK.Security
