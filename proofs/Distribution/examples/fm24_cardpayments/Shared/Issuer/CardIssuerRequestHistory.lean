import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramTransactions

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- All evidence carried through the channel precedes the step consuming the
issuer state. This includes the originating terminal receive and issuer check. -/
theorem earlierInvariant {ex} (valid : Valid ex) (bound : Nat) (prop : GFact FV PV E → Prop)
    (step : ∀ {i r σ}, Fire ex i r σ → i < bound → r ∈ allRules ++ [freshRule] →
      (∀ p ∈ r.premises, prop (p.inst E σ)) → ∀ c ∈ r.conclusions, prop (c.inst E σ))
    {i r σ} (f : Fire ex i r σ) (upto : i ≤ bound) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    prop (p.inst E σ) := by
  have earlier {k : Nat} (within : k < ex.seq.length) (ok : k < bound) :
      ∀ c ∈ ex.seq[k].1.conclusions, prop c := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨rr,hr,τ,sorted,eq⟩ := followsSteps_instance valid.2.1 within
      have pre (q : Fact TheoryTerm) (mem : q ∈ rr.premises) : prop (q.inst E τ) := by
        have prem : q.inst E τ ∈ ex.seq[k].1.premises := eq ▸ List.mem_map_of_mem mem
        rcases Execution.earlier_conclusion valid.2.1 _ within prem with empty | ⟨l,lt,made⟩
        · rw [valid.1] at empty
          exact (Multiset.not_toSet_empty _ empty).elim
        · exact ih l lt (by omega) (by omega) _ made
      intro c mem
      rw [eq] at mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact step ⟨sorted,within,eq⟩ ok hr pre q hq
  have prem : p.inst E σ ∈ (ex.seq[i]'f.within).1.premises := f.same ▸ List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion valid.2.1 _ f.within prem with empty | ⟨k,lt,made⟩
  · rw [valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact earlier (Nat.lt_trans lt f.within) (by omega) _ made

abbrev issuerTx (σ : GS) :=
  tx σ (copyAip σ "AIP_Data1") (correct σ (copyAip σ "AIP_Data1") (V σ "IAD_MAC")) (copyIad σ)
abbrev copied (t : C) := rest (txAip t) = copyTag

def Receipt (ex : Exe) (bound : Nat) (term bank t : C) := copied t →
  ∃ k < bound, ∃ σ, Fire ex k R[26] σ ∧ term = cls (Pub σ "Terminal") ∧
    bank = cls (Pub σ "Issuer") ∧ t = cls (terminalTx σ)

def CheckedReceipt (ex : Exe) (bound : Nat) (term bank t : C) :=
  Receipt ex bound term bank t ∧ (copied t →
    ∃ k < bound, ∃ σ, Fire ex k R[33] σ ∧ bank = cls (Pub σ "Issuer") ∧ t = cls (issuerTx σ))

def envelope (ex : Exe) (bound : Nat) (term bank header body : C) :=
  ∀ ch t pin, header = pair ch one → body = pair t pin → Receipt ex bound term bank t

def historyNames := ["Terminal_Ready_For_CVM_C8","Terminal_Processed_CVM_C8","Send","Recv","Issuer_Checked_AC","Issuer_Commits"]

def history (ex : Exe) (bound : Nat) (f : GFact FV PV E) : Prop :=
  let v (i : Nat) := f.args[i]?.getD (cls (lit ""))
  match f.name with
  | "Terminal_Ready_For_CVM_C8" | "Terminal_Processed_CVM_C8" => Receipt ex bound (v 0) (v 1) (v 8)
  | "Send" | "Recv" => envelope ex bound (v 0) (v 1) (v 2) (v 3)
  | "Issuer_Checked_AC" | "Issuer_Commits" => CheckedReceipt ex bound (v 1) (v 0) (v 2)
  | _ => True

abbrev carrying (ex : Exe) (bound : Nat) (p : GFact FV PV E) := p.name ∈ historyNames → history ex bound p

theorem historyStep {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (bound : Nat) {i r σ} (fire : Fire ex i r σ)
    (lt : i < bound) (mem : r ∈ allRules ++ [freshRule]) (pre : ∀ p ∈ r.premises, carrying ex bound (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions) : carrying ex bound (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs historyNames := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨List.mem_append_left _ hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[0],R[0].conclusions[0]),(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),
    (R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),
    (R[31],R[31].conclusions[1]),(R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0]),
    (R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact pre R[0].premises[0] (.head _) (by change "Send" ∈ historyNames; decide +kernel)
  · exact fun _ => ⟨i,lt,σ,fire,rfl,rfl,rfl⟩
  · intro tag
    exact (publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel)
      (by simpa only [copied,txAip,tuple,binClass,firstPair,restPair] using
        (show copied (cls (txn (F σ "PAN") (tuple (V σ "AIP_Data1") (lit "NoCopyIAD")) (V σ "CVM") (terminalX σ)
          (V σ "ATC") (V σ "AC") (V σ "IAD") (lit "C8"))) from tag))).elim
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ historyNames; decide +kernel)
  · intro ch t pin _ payload
    have eq : cls (V σ "transaction") = t := (pairEq ((binClass _ _ _).symm.trans payload)).1
    rw [← eq]
    exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ historyNames; decide +kernel)
  · have recv := pre R[33].premises[0] (.head _) (by change "Recv" ∈ historyNames; decide +kernel)
    exact ⟨recv _ _ _ (binClass ..) (binClass ..),fun _ => ⟨i,lt,σ,fire,rfl,rfl⟩⟩
  · have recv := pre R[34].premises[0] (.head _) (by change "Recv" ∈ historyNames; decide +kernel)
    refine ⟨recv _ _ _ (binClass ..) (binClass ..),fun tag => False.elim ?_⟩
    have different := neqAt valid adm θ sorts fire (p := R[34].actions[1]) (.tail _ (.head _))
      (deep.built_term (by intro h; contradiction) fire.sorted R[34].actions[1].args[0] (by decide +kernel)) rfl
    apply different
    change cls (.app "snd" [V σ "AIP"]) = copyTag
    rw [unoClass]
    simpa only [copied,txAip,tx,txnClass,transaction,restPair,firstPair] using
      (show copied (cls (tx σ (V σ "AIP") (correct σ (V σ "AIP") (lit "0000")) (V σ "IAD"))) from tag)
  · exact pre R[37].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ historyNames; decide +kernel)
  · exact pre R[38].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ historyNames; decide +kernel)
  · intro ch _ _ header _
    exact (oneNeTwo (pairEq ((binClass _ _ _).symm.trans header)).2.symm).elim

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
