import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramOrigins

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev cardAip (σ : GS) : M :=
  (tuple (V σ "AIP_Data1") (lit "CopyIAD"))

abbrev cardX (σ : GS) : M :=
  (tuple (V σ "amount") (tuple (V σ "country") (tuple (V σ "TVR") (tuple (V σ "currecy") (tuple (V σ "date") (tuple (V σ "type") (tuple (V σ "TRRE") (tuple (V σ "CVMR") (V σ "TRMD")))))))))

abbrev cardAux (σ : GS) : M :=
  (tuple (lit "0000") (tuple (cardX σ) (tuple (V σ "TRRE") (tuple (V σ "DRRE") (tuple (V σ "CID") (tuple (V σ "ATC") (tuple (V σ "TRMD") (tuple (lit "IAD") (.app "h" [(tuple (F σ "PAN") (tuple (V σ "expDate") (cardAip σ)))])))))))))

abbrev cardAuth (σ : GS) : M :=
  (.app "MAC" [(V σ "SKi"),(cardAux σ)])

abbrev cardAC (σ : GS) : M :=
  (code (F σ "MK") (V σ "ATC") (cardX σ) (cardAip σ) (cardAuth σ))

abbrev cardTx (σ : GS) : M :=
  txn (F σ "PAN") (cardAip σ) (V σ "TRMD") (cardX σ) (V σ "ATC") (cardAC σ) (tuple (lit "IAD") (cardAuth σ)) (lit "C8")

abbrev terminalAip (σ : GS) : M :=
  (cardAip σ)

abbrev terminalX (σ : GS) : M :=
  (tuple (Pub σ "amount") (tuple (lit "Switzerland") (tuple (lit "TVR") (tuple (lit "CHF") (tuple (lit "YYMMDD") (tuple (lit "Purchase") (tuple (V σ "UN") (tuple (V σ "CVMR") (V σ "TRMD")))))))))

abbrev terminalAux (σ : GS) : M :=
  (tuple (lit "0000") (tuple (terminalX σ) (tuple (V σ "UN") (tuple (V σ "DRRE") (tuple (V σ "CID") (tuple (V σ "ATC") (tuple (V σ "CVM") (tuple (V σ "IAD") (.app "h" [(tuple (F σ "PAN") (tuple (V σ "expDate") (terminalAip σ)))])))))))))

abbrev terminalAuth (σ : GS) : M :=
  (.app "MAC" [(V σ "SKi"),(terminalAux σ)])

abbrev terminalTx (σ : GS) : M :=
  txn (F σ "PAN") (terminalAip σ) (V σ "CVM") (terminalX σ) (V σ "ATC") (V σ "AC") (tuple (V σ "IAD") (terminalAuth σ)) (lit "C8")

theorem rawParts {a b c d : M} (h : cls (tuple a b) = cls (tuple c d)) :
    cls a = cls c ∧ cls b = cls d := pairEq (by simpa only [tuple,binClass] using h)

private theorem listParts {a b c d : C} (h : [a,b] = [c,d]) : a = c ∧ b = d :=
  ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

private theorem macParts {a b c d : M} (h : cls (.app "MAC" [a,b]) = cls (.app "MAC" [c,d])) :
    cls a = cls c ∧ cls b = cls d :=
  listParts (ConstructorOccurrence.application_fields "MAC" [a,b] [c,d] (macOK _) h)

private theorem derivedParts {a b c d : M} (h : cls (.app "f" [a,b]) = cls (.app "f" [c,d])) :
    cls a = cls c ∧ cls b = cls d :=
  listParts (ConstructorOccurrence.application_fields "f" [a,b] [c,d] (fOK _) h)

theorem publicNePair (s : String) (x y : M) : cls (lit s) ≠ cls (tuple x y) := by
  let model : EquationModel FV PV Exposure.Bits := { Exposure.model 0 with pub := fun _ _ => true }
  have ok : model.Respects E := by
    intro e mem σ
    repeat' first
      | exact (List.not_mem_nil mem).elim
      | obtain rfl | mem := List.mem_cons.mp mem
    all_goals first | rfl | funext p
    all_goals first
      | rfl
      | apply Bool.xor_comm
      | apply Eq.symm; apply Bool.xor_assoc
      | apply Bool.xor_self
      | apply Bool.xor_false
      | apply Exposure.bitCancelRight
      | apply Exposure.bitCancelLeft
      | apply Exposure.bitCancelMiddle
  intro eq
  exact Bool.noConfusion (show true = false from congrFun (congrArg (model.onClass ok) eq) [])

abbrev authBody (σ : GS) := tuple (terminalX σ) (tuple (terminalAip σ) (tuple (V σ "ATC") (terminalAuth σ)))

/-- The received AC, the issuer's registered key and the signed IAD identify
every field of the card transaction, including CVM and the issuer principal. -/
theorem matchTransaction {ex i σ} (valid : Valid ex) (terminal : Fire ex i R[26] σ)
    (owner : Registration ex) (quiet : ¬ Seen ex "Compromise" [owner.pan])
    (pan : owner.pan = cls (F σ "PAN"))
    (checked : cls (V σ "AC") = cls (code (F owner.subst "MK") (V σ "ATC") (terminalX σ) (terminalAip σ) (terminalAuth σ))) :
    ∃ j < i, ∃ τ, Fire ex j R[24] τ ∧ cls (F τ "PAN") = owner.pan ∧
      cls (Pub τ "Issuer") = owner.bank ∧ cls (cardTx τ) = cls (terminalTx σ) := by
  classical
  let key : M := .app "f" [F owner.subst "MK",V σ "ATC"]
  let guard := ConstructorOccurrence.exactArgs [cls key,cls (authBody σ)]
  have dirty := ConstructorOccurrence.dirtyVariable (σ := σ) (macOK guard) network
    (p := R[26].premises[1]) (t := R[26].premises[1].args[0]) (List.mem_singleton_self _)
    (v := ⟨"AC",.msg⟩) (by decide +kernel) checked
    (by simp [guard,ConstructorOccurrence.exactArgs,key,code,authBody])
  obtain ⟨ep,he,τ,j,lt,made,args⟩ := cardMacOrigin valid owner quiet (V σ "ATC") (authBody σ) terminal
    R[26].premises[1] (.tail _ (.head _)) dirty
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · have fields := listParts args
    have keys := derivedParts fields.1
    have ⟨cx,rest₁⟩ := rawParts fields.2
    have ⟨caip,rest₂⟩ := rawParts rest₁
    have ⟨catc,cauth⟩ := rawParts rest₂
    have aux := (macParts cauth).2
    have cvms := (rawParts (rawParts (rawParts (rawParts (rawParts (rawParts aux).2).2).2).2).2).2
    have ⟨cvm,lastFields⟩ := rawParts cvms
    have iad := (rawParts lastFields).1
    obtain ⟨card,cardPan,cardKey⟩ := registeredKey valid made R[24].premises[2] (by decide +kernel)
      (cls (F τ "PAN")) (cls (F τ "MK")) rfl rfl
    have identity := agreeByMaster valid (a := card) (b := owner) (cardKey.trans keys.1)
    have bank := issuingBank valid made card R[24].premises[3] (by decide +kernel) (cls (Pub τ "Issuer")) rfl
      (congrArg (fun x => [x,cls (Pub τ "Issuer")]) cardPan.symm)
    have actualPan := cardPan.symm.trans identity.1
    have actualCode : cls (cardAC τ) = cls (V σ "AC") :=
      (show cls (cardAC τ) = cls (code (F owner.subst "MK") (V σ "ATC") (terminalX σ) (terminalAip σ) (terminalAuth σ)) by
        exact (binClass _ _ _).trans ((congrArg (fun xs => MsgE.applySym "MAC" xs) args).trans (binClass _ _ _).symm)).trans checked.symm
    refine ⟨j,lt,τ,made,actualPan,bank.symm.trans identity.2,?_⟩
    change cls (cardTx τ) = cls (terminalTx σ)
    change cls (cardX τ) = cls (terminalX σ) at cx
    change cls (cardAip τ) = cls (terminalAip σ) at caip
    change cls (V τ "ATC") = cls (V σ "ATC") at catc
    change cls (cardAuth τ) = cls (terminalAuth σ) at cauth
    change cls (V τ "TRMD") = cls (V σ "CVM") at cvm
    change cls (lit "IAD") = cls (V σ "IAD") at iad
    simp only [cardTx,terminalTx,txnClass,show cls (F τ "PAN") = cls (F σ "PAN") from actualPan.trans pan,
      cx,caip,cvm,catc,actualCode,show cls (tuple (lit "IAD") (cardAuth τ)) = cls (tuple (V σ "IAD") (terminalAuth σ)) by
        simp only [tuple,binClass,iad,cauth]]
  · exact (publicNePair "0000" _ _ (rawParts (listParts args).2).1).elim
  · exact (publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel)
      (rawParts (rawParts (rawParts (listParts args).2).2).1).2).elim
  · exact (publicNePair "0000" _ _ (rawParts (listParts args).2).1).elim

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
