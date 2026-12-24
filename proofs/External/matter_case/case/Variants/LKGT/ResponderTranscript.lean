import External.matter_case.case.Variants.LKGT.SigmaCipher
import External.matter_case.case.Variants.LKGT.HandshakeKeys

namespace MatterCASE.ResponderTranscript
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures SigmaShares

private theorem kdf {a b c d e f : M} (h : cls (.app "kdf" [a,b,c]) = cls (.app "kdf" [d,e,f])) :
    [cls a,cls b,cls c] = [cls d,cls e,cls f] :=
  ConstructorOccurrence.application_fields "kdf" [a,b,c] [d,e,f] (symbolSound (by decide) _) h

private theorem kdfCong {a b c d e : M} (ss : cls a = cls c) (salt : cls b = cls d) :
    cls (.app "kdf" [a,b,e]) = cls (.app "kdf" [c,d,e]) :=
  Msg.cls_eq_iff.mpr ((EqE.cong "kdf" [] [b,e] (Msg.cls_eq_iff.mp ss)).trans
    (EqE.cong "kdf" [c] [e] (Msg.cls_eq_iff.mp salt)))

private theorem digestCong {a b : M} (h : cls a = cls b) : cls (digest a) = cls (digest b) :=
  Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp h))

private theorem cipherCong (as bs : List M) (h : as.map cls = bs.map cls) :
    cls (.app "aead_enc" as) = cls (.app "aead_enc" bs) := by
  exact (Msg.cls_app "aead_enc" as).trans ((congrArg (MsgE.applySym "aead_enc") h).trans (Msg.cls_app "aead_enc" bs).symm)

private theorem registeredName {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "NOsK")
    {node noc claimed fid pk sig : M} (idField : (p.inst E σ).args[0]? = some (cls node))
    (nocField : (p.inst E σ).args[3]? = some (cls noc)) (eq : cls noc = cls (pair (triple claimed fid pk) sig)) :
    cls node = cls claimed := by
  obtain ⟨ep,he,τ,j,_,registered,same⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[1],R[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have cert := (Option.some.inj ((col same 3).trans nocField)).trans eq
  exact (Option.some.inj ((col same 0).trans idField)).symm.trans (parts (parts cert).1).1

theorem matched {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (fire : Execution.Fired T ex i R[11] σ) (sent : Execution.Fired T ex j R[10] τ)
    (cipher : SigmaCipher.cipherArgs SigmaCipher.outputI τ = SigmaCipher.cipherArgs SigmaCipher.inputR σ) :
    (R[10].actions[3].inst E τ).args = (R[11].actions[2].inst E σ).args[1]?.toList ++
      (R[11].actions[2].inst E σ).args[0]?.toList ++ (R[11].actions[2].inst E σ).args.drop 2 := by
  have cs := List.cons.inj cipher
  have keys := List.cons.inj (kdf cs.1)
  have salt := parts (List.cons.inj keys.2).1
  have transcript := parts (digestInj salt.2)
  have nodeI := registeredName valid sent R[10].premises[2] (List.getElem_mem ..) rfl
    (node := v τ "iNid") (noc := v τ "nocI") rfl rfl (parts (List.cons.inj cs.2).1).1
  obtain ⟨ep,he,ρ,k,_,start,left⟩ := sent.origin valid R[10].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,κ,l,_,response,right⟩ := fire.origin valid R[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[9],R[9].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have msg1 := ((Option.some.inj (col left 4)).trans transcript.1).trans (Option.some.inj (col right 4)).symm
  have msg2 := transcript.2.trans (Option.some.inj (col right 5)).symm
  have rawI : cls (fresh τ "iEphsK") = cls (fresh ρ "iEphsK") := (Option.some.inj (col left 3)).symm
  have rawR : cls (fresh κ "rEphsK") = cls (fresh σ "rEphsK") := Option.some.inj (col right 2)
  have ownI := ((Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp rawI))).trans
    (parts (parts (parts (parts (parts msg1).2).2).2).2).1).trans (Option.some.inj (col right 3))
  have rest := parts (parts (parts (parts msg2).2).2).2
  have ownR := rest.1.trans (Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp rawR)))
  have cert := (parts (List.cons.inj (List.cons.inj (SigmaCipher.fields rest.2)).2).1).1.symm
  have name := registeredName valid response R[9].premises[1] (List.getElem_mem ..) rfl
    (node := v κ "rNid") (noc := v κ "nocR") rfl rfl cert
  have nodeR := name.symm.trans (Option.some.inj (col right 0))
  have msg3 : cls (SigmaCipher.outputI.inst τ) = cls (SigmaCipher.inputR.inst σ) :=
    pairClassCong rfl (cipherCong _ _ cipher)
  have sk := kdfCong (e := .pub "SessionKeys".toUTF8) keys.1
    (pairClassCong salt.1 (digestCong (pairClassCong transcript.1 (pairClassCong transcript.2 msg3))))
  have fid : cls (fresh τ "fid") = cls (fresh σ "fid") := by
    obtain ⟨δ,f,made,ff,ipk⟩ := registration valid sent R[10].premises[3] (List.getElem_mem ..)
      rfl (fid := cls (fresh τ "fid")) (ipk := cls (v τ "ipk")) rfl rfl
    obtain ⟨η,g,made',gg,ipk'⟩ := registration valid fire R[11].premises[2] (List.getElem_mem ..)
      rfl (fid := cls (fresh σ "fid")) (ipk := cls (v σ "ipk")) rfl rfl
    exact (ff.symm.trans (sameFabric valid made made' ((ipk.trans salt.1).trans ipk'.symm))).trans gg
  have cons {a b : Q} {xs ys : List Q} (head : a = b) (tail : xs = ys) : a :: xs = b :: ys := by rw [head,tail]
  exact cons nodeI (cons nodeR (cons fid (cons ownI (cons ownR (cons sk rfl)))))

end MatterCASE.ResponderTranscript
