import External.imessage_pq3.model.SessionEvents

namespace iMessagePQ3.KeyOrigin
open Tamarin.Semantics CausalPredecessor SessionIndex SessionEvents
variable {tr : Trace FV PV E}
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def DHSource (tr : Trace FV PV E) (t : Rat) (id me peer pk : Q) :=
  ByTime tr t "ECDHKeyGen" [id,me,peer,pk] ∨ ∃ u, tr.actionOccursAt (row "ECDHPreKeyGen" [me,pk]) u ∧ u < t

def SecretSource (tr : Trace FV PV E) (t : Rat) (id me peer secret pk : Q) :=
  ByTime tr t "NewKemSS" [id,me,peer,secret,pk] ∨ ByTime tr t "DecapKemSS" [id,me,peer,secret,pk]

def OptionalSource (tr : Trace FV PV E) (t : Rat) (id me peer pk : Q) :=
  ByTime tr t "NewKemPublicKey" [id,me,peer,pk] ∨ pk = noneKey

private theorem optionalWiden {u t id me peer pk} (h : OptionalSource tr u id me peer pk) (lt : u < t) :
    OptionalSource tr t id me peer pk := h.imp (fun seen => seen.earlier lt) (fun eq => eq)

private def viewdh : List TermProjection := [⟨"Session",false,[.arg 0, .arg 3, .arg 6, .app "exp" [.pub "g",.arg 4]]⟩]

theorem dhEarlier {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {id me peer pk : Q} (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) viewdh (p.inst E σ) =
      some [id,me,peer,pk]) : DHSource tr t id me peer pk := by
  obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.origin viewdh
    [(R[12],R[12].conclusions[1]), (R[14],R[14].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1])] (by decide +kernel) fire p hp key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[12].actions[10] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    obtain ⟨ep,he,pre,preTime,preLt,prefire,preEq⟩ := σfire.origin R[14].premises[3] (List.getElem_mem ..)
    change ep ∈ [(R[2],R[2].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    replace preEq := congrArg (fun f : GFact FV PV E => f.args) preEq
    change [cls (pre ⟨"A",.pub⟩),cls (pre ⟨"preKey",.fresh⟩)] = [cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"ecdhSk",.fresh⟩)] at preEq
    simp only [List.cons.injEq,and_true] at preEq
    have generated := prefire.action R[2].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt (row "ECDHPreKeyGen" [cls (pre ⟨"A",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, pre ⟨"preKey",.fresh⟩])]) _ at generated
    have power := Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp preEq.2))
    change cls (.app "exp" [.pub "g".toUTF8,pre ⟨"preKey",.fresh⟩]) = cls (.app "exp" [.pub "g".toUTF8,σ ⟨"ecdhSk",.fresh⟩]) at power
    rw [preEq.1,power] at generated
    exact Or.inr ⟨preTime,generated,Std.lt_trans preLt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[18].actions[8] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, σ ⟨"ecdhSk",.fresh⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[19].actions[8] (List.getElem_mem ..),Std.le_of_lt lt⟩

theorem dhAt (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t) (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    DHSource tr t (atIndex ss 0) (atIndex ss 2) (atIndex ss 3) (atIndex keys 1) := by
  obtain ⟨ep,he,σ,σfire,rfl,rfl⟩ := together valid session used
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨t,σfire.action R[12].actions[10] (List.getElem_mem ..),Std.le_refl _⟩
  · exact dhEarlier σfire R[13].premises[2] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · obtain ⟨ep,he,pre,preTime,preLt,prefire,preEq⟩ := σfire.origin R[14].premises[3] (List.getElem_mem ..)
    change ep ∈ [(R[2],R[2].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    replace preEq := congrArg (fun f : GFact FV PV E => f.args) preEq
    change [cls (pre ⟨"A",.pub⟩),cls (pre ⟨"preKey",.fresh⟩)] = [cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"ecdhSk",.fresh⟩)] at preEq
    simp only [List.cons.injEq,and_true] at preEq
    have generated := prefire.action R[2].actions[2] (List.getElem_mem ..)
    change tr.actionOccursAt (row "ECDHPreKeyGen" [cls (pre ⟨"A",.pub⟩),cls (.app "exp" [.pub "g".toUTF8, pre ⟨"preKey",.fresh⟩])]) _ at generated
    have power := Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp preEq.2))
    change cls (.app "exp" [.pub "g".toUTF8,pre ⟨"preKey",.fresh⟩]) = cls (.app "exp" [.pub "g".toUTF8,σ ⟨"ecdhSk",.fresh⟩]) at power
    rw [preEq.1,power] at generated
    exact Or.inr ⟨preTime,generated,preLt⟩
  · exact dhEarlier σfire R[15].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inl ⟨t,σfire.action R[18].actions[8] (List.getElem_mem ..),Std.le_refl _⟩
  · exact Or.inl ⟨t,σfire.action R[19].actions[8] (List.getElem_mem ..),Std.le_refl _⟩
  · exact dhEarlier σfire R[20].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact dhEarlier σfire R[21].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
private def viewss : List TermProjection := [⟨"Session",false,[.arg 0, .arg 3, .arg 6, .arg 11, .arg 12]⟩]

theorem kemEarlier {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {id me peer secret pk : Q} (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) viewss (p.inst E σ) =
      some [id,me,peer,secret,pk]) : SecretSource tr t id me peer secret pk := by
  obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.origin viewss
    [(R[12],R[12].conclusions[1]), (R[14],R[14].conclusions[0]), (R[18],R[18].conclusions[1]), (R[21],R[21].conclusions[0])] (by decide +kernel) fire p hp key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (σ ⟨"kemSS",.fresh⟩),cls (σ ⟨"theirKemPk",.msg⟩)] = some [id,me,peer,secret,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[12].actions[11] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "decap" [σ ⟨"kemEncap",.msg⟩, σ ⟨"kemSk",.fresh⟩]),cls (.app "pqpk" [σ ⟨"kemSk",.fresh⟩])] = some [id,me,peer,secret,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr ⟨u,σfire.action R[14].actions[15] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (σ ⟨"kemSS",.fresh⟩),cls (σ ⟨"theirKemPk",.msg⟩)] = some [id,me,peer,secret,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[18].actions[10] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "decap" [σ ⟨"kemEncap",.msg⟩, σ ⟨"kemSk",.fresh⟩]),cls (.app "pqpk" [σ ⟨"kemSk",.fresh⟩])] = some [id,me,peer,secret,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr ⟨u,σfire.action R[21].actions[15] (List.getElem_mem ..),Std.le_of_lt lt⟩

theorem secretAt (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t) (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    SecretSource tr t (atIndex ss 0) (atIndex ss 2) (atIndex ss 3) (atIndex keys 7) (atIndex keys 8) := by
  obtain ⟨ep,he,σ,σfire,rfl,rfl⟩ := together valid session used
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨t,σfire.action R[12].actions[11] (List.getElem_mem ..),Std.le_refl _⟩
  · exact kemEarlier σfire R[13].premises[2] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inr ⟨t,σfire.action R[14].actions[15] (List.getElem_mem ..),Std.le_refl _⟩
  · exact kemEarlier σfire R[15].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inl ⟨t,σfire.action R[18].actions[10] (List.getElem_mem ..),Std.le_refl _⟩
  · exact kemEarlier σfire R[19].premises[3] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact kemEarlier σfire R[20].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inr ⟨t,σfire.action R[21].actions[15] (List.getElem_mem ..),Std.le_refl _⟩
private def viewnew : List TermProjection := [⟨"Session",false,[.arg 0, .arg 3, .arg 6, .arg 10]⟩]

theorem optionalNewEarlier {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {id me peer pk : Q} (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) viewnew (p.inst E σ) =
      some [id,me,peer,pk]) : OptionalSource tr t id me peer pk := by
  obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.origin viewnew
    [(R[12],R[12].conclusions[1]), (R[14],R[14].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] (by decide +kernel) fire p hp key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "None" [])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr rfl
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "None" [])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr rfl
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "None" [])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr rfl
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "None" [])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr rfl
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩)] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[20].actions[9] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (σ ⟨"maybeTheirNewKemPk",.msg⟩)] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[21].actions[10] (List.getElem_mem ..),Std.le_of_lt lt⟩

theorem maybeNewAt (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t) (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    OptionalSource tr t (atIndex ss 0) (atIndex ss 2) (atIndex ss 3) (atIndex keys 6) := by
  obtain ⟨ep,he,σ,σfire,rfl,rfl⟩ := together valid session used
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr rfl
  · exact optionalNewEarlier σfire R[13].premises[2] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inr rfl
  · exact optionalNewEarlier σfire R[15].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨t,σfire.action R[20].actions[9] (List.getElem_mem ..),Std.le_refl _⟩
  · exact Or.inl ⟨t,σfire.action R[21].actions[10] (List.getElem_mem ..),Std.le_refl _⟩
private def viewtheir : List TermProjection := [⟨"Session",false,[.arg 0, .arg 3, .arg 6, .arg 9]⟩]

theorem optionalTheirEarlier {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    {id me peer pk : Q} (key : StateProvenance.key (KeyExpr.classAlgebra FV PV E) viewtheir (p.inst E σ) =
      some [id,me,peer,pk]) : OptionalSource tr t id me peer pk := by
  obtain ⟨ep,he,σ,u,lt,σfire,data⟩ := StateProvenance.origin viewtheir
    [(R[12],R[12].conclusions[1]), (R[14],R[14].conclusions[0]), (R[18],R[18].conclusions[1])] (by decide +kernel) fire p hp key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "Just" [σ ⟨"theirKemPk",.msg⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inl ⟨u,σfire.action R[12].actions[12] (List.getElem_mem ..),Std.le_of_lt lt⟩
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "None" [])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact Or.inr rfl
  · change some [cls (σ ⟨"id",.fresh⟩),cls (σ ⟨"Me",.pub⟩),cls (σ ⟨"Them",.pub⟩),cls (.app "Just" [σ ⟨"theirKemPk",.msg⟩])] = some [id,me,peer,pk] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    exact optionalWiden (optionalNewEarlier σfire R[18].premises[4] (List.getElem_mem ..) (by rw [StateProvenance.key_inst]; rfl)) lt

theorem theirAt (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t) (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    OptionalSource tr t (atIndex ss 0) (atIndex ss 2) (atIndex ss 3) (atIndex keys 5) := by
  obtain ⟨ep,he,σ,σfire,rfl,rfl⟩ := together valid session used
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨t,σfire.action R[12].actions[12] (List.getElem_mem ..),Std.le_refl _⟩
  · exact optionalTheirEarlier σfire R[13].premises[2] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact Or.inr rfl
  · exact optionalTheirEarlier σfire R[15].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact optionalNewEarlier σfire R[18].premises[4] (List.getElem_mem ..) (by rw [StateProvenance.key_inst]; rfl)
  · exact optionalTheirEarlier σfire R[19].premises[3] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact optionalTheirEarlier σfire R[20].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)
  · exact optionalTheirEarlier σfire R[21].premises[1] (List.getElem_mem ..)
        (by rw [StateProvenance.key_inst]; rfl)

end iMessagePQ3.KeyOrigin
