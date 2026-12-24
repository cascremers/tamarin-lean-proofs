import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlFlow

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

theorem initialization (ctx : Context) {r : Rule}
    (hr : r ∈ [Rules[0], Rules[1], Rules[2], Rules[3], Rules[4], Rules[5], Rules[6], Rules[7], Rules[8], Rules[9], Rules[10], Rules[11], Rules[12], Rules[13], Rules[14], Rules[15], Rules[16]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.tail _ (.head _)))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · exact atomSafe (pre _ (.head _))
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact atomSafe a.2
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _))),i,σ,f,rfl⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact atomSafe a.2.1
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1⟩
  · have a := (pre _ (.head _))
    exact ⟨atomSafe a.2.2.1,atomSafe a.2.2.2⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  · have a := (pre _ (.head _))
    exact ⟨atomSafe a.2.2.1,atomSafe a.2.2.2.1,atomSafe a.2.2.2.2.1,atomSafe a.2.2.2.2.2⟩
  · have a := (pre _ (.head _))
    exact a.2
  · have a := (pre _ (.head _))
    exact ⟨atomSafe (x := (X σ "election.1")) a.1.1,atomSafe (x := (X σ "signature.1")) a.1.2⟩
  · have a := (pre _ (.head _))
    exact ⟨⟨⟨i,σ,f,rfl,rfl⟩,a.1⟩,a.2⟩

theorem voting (ctx : Context) {r : Rule}
    (hr : r ∈ [Rules[17], Rules[18], Rules[19], Rules[20], Rules[21], Rules[22], Rules[23], Rules[24], Rules[25], Rules[26], Rules[27], Rules[28], Rules[29], Rules[30], Rules[31], Rules[32], Rules[33], Rules[34], Rules[35], Rules[36], Rules[37], Rules[38]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.2.1⟩
  · have a := (pre _ (.head _))
    exact ⟨atomSafe a.2.1,True.intro,privateKey (X σ "id_seed.1"),True.intro,a.2.2.2⟩
  · have a := (pre _ (.head _))
    have msg := (pre _ (.tail _ (.head _)))
    exact ⟨a.1,a.2,msg.2⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    have ready : Safe ctx (X σ "RC_Set.1") := a.2.2
    rw [returnChecked (ctx := ctx) f] at ready
    exact ⟨a.1,a.2.1,returnMatch a.1 ready⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2,confirmation (ctx := ctx) f⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.2.1⟩
  · have a := (pre _ (.head _))
    have h : (X σ "X_J.1") = (X σ "j.1") := a.2.2.1
    have seen : Confirmed ctx (honest (X σ "id_seed.1")) (X σ "globalCGKP.1") (X σ "X_J.1") := a.2.2.2
    rw [h] at seen
    exact ⟨atomSafe a.2.1,confirmed a.1 seen⟩
  · have a := (pre _ (.head _))
    have msg := (pre _ (.tail _ (.head _)))
    exact ⟨a.1,a.2,msg.2⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    have h : (X σ "X_J.1") = (X σ "j.1") := a.2.1
    have ok : Safe ctx (X σ "offeredFC.1") := a.2.2
    rw [finalChecked (ctx := ctx) f] at ok
    change Recorded ctx (honest (X σ "id_seed.1")) (X σ "globalCGKP.1") (X σ "X_J.1")
    rw [h]
    exact (ok (X σ "globalCGKP.1") (X σ "j.1") (X σ "id_seed.1") a.1 rfl).2 rfl
  · exact ⟨honest (X σ "id_seed.1"),(X σ "globalCGKP.1"),(X σ "X_J.1"),rfl,(pre _ (.head _))⟩

theorem registration (ctx : Context) {r : Rule}
    (hr : r ∈ [Rules[39], Rules[40], Rules[41], Rules[42], Rules[43], Rules[44], Rules[45], Rules[46], Rules[47], Rules[48], Rules[49], Rules[50], Rules[51], Rules[52], Rules[53], Rules[54]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨(pre _ (.tail _ (.head _))),i,σ,f,rfl⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact atomSafe a.1
  · have a := (pre _ (.head _))
    exact ⟨atomSafe a.1,distinctKey a,outsider a _ _,outsider a _ _,disclosed a⟩
  · have a := (pre _ (.head _))
    exact a.1
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a

theorem server (ctx : Context) {r : Rule}
    (hr : r ∈ [Rules[55], Rules[56], Rules[57], Rules[58], Rules[59], Rules[60], Rules[61], Rules[62], Rules[63], Rules[64], Rules[65], Rules[66], Rules[67], Rules[68], Rules[69], Rules[70], Rules[71], Rules[72], Rules[73], Rules[74], Rules[75], Rules[76], Rules[77], Rules[78], Rules[79], Rules[80], Rules[81], Rules[82], Rules[83], Rules[84]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨(pre _ (.head _)),pkChecked (ctx := ctx) f⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2,proofChecked (ctx := ctx) f⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact ⟨a.1,verify a.2.1 a.2.2 (weightChecked (ctx := ctx) f)
      (atX (ctx := ctx) f "C.1") (atX (ctx := ctx) f "P.1")⟩
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    obtain ⟨_,_,_,_,_,_,same,_⟩ := a.2
    have h : (X σ "W.1") = weight (key (X σ "ClientId.1")) (vote (X σ "j.1")) := same
    change Safe ctx (code (key (X σ "globalCGKP.1")) (X σ "W.1"))
    rw [h]
    exact challenge a.1 (X σ "ClientId.1")
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2,(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    have ok : Safe ctx (X σ "CM.1") := a.2.2
    have same := signatureChecked (ctx := ctx) f
    rw [same] at ok
    exact ⟨a.1,a.2.1,same,ok (X σ "globalCGKP.1") (X σ "j.1") a.1⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,record (ctx := ctx) f a.2.2.1 a.2.1,a.2.2.1⟩
  · have a := (pre _ (.head _))
    refine ⟨pkey (key (X σ "election.1")),(X σ "globalCGKP.1"),key (X σ "signature.1"),(X σ "ClientId.1"),(X σ "C.1"),(X σ "W.1"),(X σ "EC.1"),(X σ "PkId.1"),(X σ "P.1"),code (key (X σ "globalCGKP.1")) (X σ "CM.1"),(X σ "j.1"),?_,
      atX (ctx := ctx) f "j.1",atX (ctx := ctx) f "C.1",atX (ctx := ctx) f "W.1",
      atX (ctx := ctx) f "EC.1",atX (ctx := ctx) f "P.1",a.2.1,a.2.2.2⟩
    rfl
  · have a := (pre _ (.head _))
    have h : (X σ "CM.1") = weight (key (X σ "ClientId.1")) (auth (X σ "ClientId.1")) := a.2.2
    change Safe ctx (code (key (X σ "globalCGKP.1")) (X σ "CM.1"))
    rw [h]
    exact finalCode a.1 a.2.1

end Scytl_Voting_System.Safety.Check
