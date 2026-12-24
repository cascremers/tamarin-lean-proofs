import Distribution.examples.sapic.export.SSH.Shared.SshBoundedChannelHistory

namespace SSH.Bounded.Channel
open Tamarin.Semantics ConstructorOccurrence
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def cipher : Pattern := { name := "senc", retained := some (.arg 0), views := fun f => if f.text == "sdec" then some (.project true (.arg 0)) else none }
theorem cipherOK (g : Guard E) : (model cipher g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
      exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

def kdfOK (f : String) (hf : f = "kdfPtoS" ∨ f = "kdfStoP") (g : Guard E) : (model f g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals rcases hf with rfl|rfl
    all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
      exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

abbrev transcript (k a b : M) := hash (pair k (pair a b))
abbrev powerOf (x y : M) : M := .app "exp" [x,y]
abbrev derive (f : FunctionSymbolName) (x h : M) : M := .app f [pair x h]
abbrev pKey (x h : M) := derive "kdfPtoS" x h
abbrev sKey (x h : M) := derive "kdfStoP" x h

theorem kdfSeparate (x h y h' : M) : Q (pKey x h) ≠ Q (sKey y h') := by
  intro eq
  let g : Guard E := fun _ => true
  have bits := congrFun (congrArg Prod.snd ((model "kdfPtoS" g).sound (kdfOK _ (.inl rfl) _) (Msg.cls_eq_iff.mp eq))) [false]
  exact Bool.noConfusion (show true = false from bits)

theorem transcriptFields {k a b k' a' b'} (eq : Q (transcript k a b) = Q (transcript k' a' b')) :
    Q k = Q k' ∧ Q a = Q a' ∧ Q b = Q b' := by
  have fields := pairParts (hashInjective eq)
  exact ⟨fields.1,pairParts fields.2⟩

theorem pKeyFields {x y k a b k' a' b'} (eq : Q (pKey x (transcript k a b)) = Q (pKey y (transcript k' a' b'))) :
    Q k = Q k' ∧ Q a = Q a' ∧ Q b = Q b' := by
  have same := application_fields "kdfPtoS" [pair x (transcript k a b)] [pair y (transcript k' a' b')]
    (kdfOK _ (.inl rfl) _) eq
  exact transcriptFields (pairParts (List.cons.inj same).1).2

def labelModel (s : String) : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun t => fun _ => decide (t = s.toUTF8),fun f xs => (Exposure.operation f).run xs⟩
theorem labelOK (s : String) : (labelModel s).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
    exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)
abbrev labelBit (s : String) (x : C) := (labelModel s).onClass (labelOK s) x []
theorem separateLabel {x y : M} (s : String) (a : labelBit s (Q x) = true) (b : labelBit s (Q y) = false) : Q x ≠ Q y :=
  fun eq => Bool.noConfusion (a.symm.trans ((congrArg (labelBit s) eq).trans b))

def cipherArgs (n : Nat) : List TheoryTerm :=
  ((obligations cipher signatureCols [ruleAt n]).filterMap (fun (_,s) => match s with
    | .application xs => some xs | _ => none)).getD 0 []
abbrev cipherNos := [26,31,40,44,48,52,56,76,106,110,118,125,131,152]
abbrev Sent (ex : Exe) (i : Nat) (body key : C) := ∃ n ∈ cipherNos, ∃ j τ, j < i ∧ Fire ex j (ruleAt n) τ ∧
  (cipherArgs n).map (fun x => Q (x.inst τ)) = [body,key]

inductive Receipt | sourceRequest | remoteRequest | answer
open Receipt
abbrev readNo : Receipt → Nat | sourceRequest => 35 | remoteRequest => 122 | answer => 78
abbrev digestS (σ : GS) := transcript (pk (σ sVar)) (V σ "A.2") (share (F σ "b.1"))
abbrev digestP (remote : Bool) (σ : GS) := transcript (pk (σ sVar)) (share (F σ (ephemeral remote))) (V σ (peer remote))
abbrev clientKey (dir : FunctionSymbolName) (remote : Bool) (σ : GS) :=
  derive dir (powerOf (V σ (peer remote)) (F σ (ephemeral remote))) (digestP remote σ)
abbrev serverKey (σ : GS) := pKey (powerOf (V σ "A.2") (F σ "b.1")) (digestS σ)
abbrev packetKey : Receipt → GS → M
  | sourceRequest => clientKey "kdfStoP" false | remoteRequest => clientKey "kdfStoP" true | answer => serverKey
abbrev packetBody : Receipt → GS → M
  | sourceRequest,σ => pair (V σ "lvl.1") (pair (V σ "ms.1") (lit "sign_req"))
  | remoteRequest,σ => pair (V σ "lvl.2") (pair (V σ "ms.2") (lit "sign_req"))
  | answer,σ => pair (lit "user_answer") (pair (V σ "nestlvl.1") (V σ "sig2.2"))

theorem decoded {ex i σ} (mode : Receipt) (valid : Valid ex) (fire : Fire ex i (ruleAt (readNo mode + 2)) σ) :
    Sent ex i (Q (packetBody mode σ)) (Q (packetKey mode σ)) := by
  classical
  let base := readNo mode
  obtain ⟨ep,found,τ,u,lt,splitter,same⟩ := fire.origin valid (arg0 (base+2)) (by cases mode <;> exact .head _)
  have unique : deep.producers (arg0 (base+2)).name = [(ruleAt (base+1),conc0 (base+1))] := by cases mode <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,χ,v,_,openPacket,old⟩ := splitter.origin valid (arg0 (base+1)) (by cases mode <;> exact .head _)
  have unique : deep.producers (arg0 (base+1)).name = [(ruleAt base,conc0 base)] := by cases mode <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  have body : Q (V τ "x.4") = Q (packetBody mode σ) := by cases mode <;> exact congrArg (field 0) same
  have key : Q (packetKey mode χ) = Q (V τ "x.5") := by
    cases mode <;> exact (pairParts (congrArg (field 0) old)).2
  have keep : Q (packetKey mode χ) = Q (packetKey mode σ) := by
    cases mode with
    | sourceRequest =>
      have h0 : Q (F χ "a.1") = Q (F σ "a.1") :=
        (congrArg (field 1) old).trans (congrArg (field 1) same)
      have h1 : Q (V χ "B.1") = Q (V σ "B.1") :=
        (congrArg (field 5) old).trans (congrArg (field 5) same)
      have h2 : Q (F χ "skS.1") = Q (F σ "skS.1") :=
        (congrArg (field 4) old).trans (congrArg (field 4) same)
      simp only [packetKey,clientKey,serverKey,digestS,digestP,derive,pKey,transcript,powerOf,pk,share,pair,hash,ephemeral,peer,Msg.cls_app,List.map_cons,List.map_nil,ite_false,ite_true,Bool.false_eq_true,h0,h1,h2]
    | remoteRequest =>
      have h0 : Q (F χ "aR.1") = Q (F σ "aR.1") :=
        (congrArg (field 1) old).trans (congrArg (field 1) same)
      have h1 : Q (V χ "B.3") = Q (V σ "B.3") :=
        (congrArg (field 13) old).trans (congrArg (field 13) same)
      have h2 : Q (F χ "skS.1") = Q (F σ "skS.1") :=
        (congrArg (field 5) old).trans (congrArg (field 5) same)
      simp only [packetKey,clientKey,serverKey,digestS,digestP,derive,pKey,transcript,powerOf,pk,share,pair,hash,ephemeral,peer,Msg.cls_app,List.map_cons,List.map_nil,ite_false,ite_true,Bool.false_eq_true,h0,h1,h2]
    | answer =>
      have h0 : Q (F χ "b.1") = Q (F σ "b.1") :=
        (congrArg (field 1) old).trans (congrArg (field 1) same)
      have h1 : Q (V χ "A.2") = Q (V σ "A.2") :=
        (congrArg (field 9) old).trans (congrArg (field 9) same)
      have h2 : Q (F χ "skS.1") = Q (F σ "skS.1") :=
        (congrArg (field 4) old).trans (congrArg (field 4) same)
      simp only [packetKey,clientKey,serverKey,digestS,digestP,derive,pKey,transcript,powerOf,pk,share,pair,hash,ephemeral,peer,Msg.cls_app,List.map_cons,List.map_nil,ite_false,ite_true,Bool.false_eq_true,h0,h1,h2]
  let wanted := [Q (V τ "x.4"),Q (V τ "x.5")]
  have dirty := dirtyAt (symbol := cipher) (guard := exactArgs wanted) (σ := τ) (p := arg0 (base+1))
    (t := (arg0 (base+1)).args.getD 0 (.pub "")) (args := [.var (msg "x.4"),.var (msg "x.5")])
    (cipherOK _) signatureCols (by cases mode <;> decide +kernel) (by cases mode <;> decide +kernel)
    (decide_eq_true rfl)
  obtain ⟨ep,found,ρ,j,before,made,hit⟩ := earlier cipher _ _ signatureCols valid splitter (arg0 (base+1))
    (by cases mode <;> exact .head _) dirty
  let entry (n : Nat) := (ruleAt n,Site.application (cipherArgs n))
  change ep ∈ cipherNos.map entry at found
  obtain ⟨n,member,rfl⟩ := List.mem_map.mp found
  have fields := arguments_of_hit hit
  change _ = [Q (V τ "x.4"),Q (V τ "x.5")] at fields
  rw [body,← key,keep] at fields
  exact ⟨n,member,j,ρ,by omega,made,fields⟩

end
end SSH.Bounded.Channel
