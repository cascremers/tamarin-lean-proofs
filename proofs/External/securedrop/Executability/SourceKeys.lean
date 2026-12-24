import External.securedrop.Executability.PrivateKeys

namespace SecureDrop.SourceKeys
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
open PrivateKeys (sourceSecret)
set_option maxHeartbeats 1500000

def network : Columns :=
  [("NonPQSecKey",[0]),("K",[0]),("In",[0]),("Out",[0]),("Client",[2]),("Client_In",[2]),
   ("Client_Out",[2]),("Server",[2]),("Server_In",[2]),("Server_Out",[2]),("Challenged",[4,5]),
   ("Submission",[2]),("Journalist_Recv",[2])]
def keyCols : Columns := ("LongTerm_Source_Key",[0,1]) :: network
private abbrev sym := target .derivation
private abbrev sites := obligations sym keyCols rules

theorem signature : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem differentTags {s t : String} (different : s ≠ t) {a b : M} :
    cls (pair (lit s) a) ≠ cls (pair (lit t) b) := by
  intro h
  have raw := TamarinDyLean.freeMessage_injective signature (by decide +kernel)
    (a := lit s) (b := lit t) rfl rfl (parts h).1
  exact different (String.toByteArray_inj.mp (Term.pub.inj raw))

abbrev col {a b : GFact FV PV E} (eq : a = b) (i : Nat) :=
  congrArg (fun (f : GFact FV PV E) => f.args[i]?) eq

/-- A registered source's derived APKE secret cannot enter a selected network
field before its reveal. The fetching and PKE derivations can be published by
the post-quantum rule and are distinguished by their literal input tags. -/
theorem clearBefore {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {j τ tag} (issued : Execution.Fired T ex j R[17] τ) (value : fr τ "passphrase" = .fresh tag)
    {cutoff} (quiet : PrivateKeys.Quiet ex.trace .passphrase (.fresh tag) cutoff)
    {i r σ} (fire : Execution.Fired T ex i r σ) (bound : i ≤ cutoff) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    Clear (exactArgs [cls (pair (lit "apke") (.fresh tag))]) (respects .derivation _) keyCols (p.inst E σ) := by
  classical
  let wanted := [cls (pair (lit "apke") (.fresh tag))]
  let guard := exactArgs wanted
  let key := sourceSecret (.fresh tag)
  intro x hx
  apply Classical.byContradiction
  intro dirty
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := earlier sym guard (respects .derivation guard) keyCols valid fire p mem (fun safe => dirty (safe x hx))
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact differentTags (s := "fetch") (t := "apke") (by decide) (List.cons.inj (arguments_of_hit hit)).1
    | exact differentTags (s := "pke") (t := "apke") (by decide) (List.cons.inj (arguments_of_hit hit)).1
    | skip
  · obtain ⟨ep,he,ν,v,_,reg,eq⟩ := step.origin valid R[21].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[17],R[17].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have sk : cls (sourceSecret (fr ν "passphrase")) = cls (msg ρ "s_apke_sk") := Option.some.inj (col eq 2)
    have h := congrArg Prod.snd ((model sym guard).sound (respects .derivation guard) (Msg.cls_eq_iff.mp sk))
    change ((model sym guard).eval (msg ρ "s_apke_sk")).2 ≠ clear at hit
    have observe : ((model sym guard).eval (sourceSecret (fr ν "passphrase"))).2 =
        fun _ => guard [cls (pair (lit "apke") (fr ν "passphrase"))] :=
      observedApplication sym guard [pair (lit "apke") (fr ν "passphrase")] rfl
    rw [← h,observe] at hit
    have same : [cls (pair (lit "apke") (fr ν "passphrase"))] = wanted := by
      apply Classical.byContradiction
      intro ne
      apply hit
      funext path
      exact decide_eq_false ne
    have ks : cls (sourceSecret (fr ν "passphrase")) = cls key :=
      Msg.cls_eq_iff.mpr (.cong "kdf" [] [] (Msg.cls_eq_iff.mp (List.cons.inj same).1))
    have ev := (step.firingAt valid).action R[21].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Reveal_Source_APKE" [cls (pk (msg ρ "s_apke_sk"))]) _ at ev
    have pe : cls (pk (msg ρ "s_apke_sk")) = cls (pk key) :=
      Msg.cls_eq_iff.mpr (.cong "pk" [] [] (Msg.cls_eq_iff.mp (sk.symm.trans ks)))
    rw [pe] at ev
    exact quiet _ (Rat.natCast_lt_natCast.mpr (by omega)) ev
  · have same : cls (msg ρ "x1") = cls (pair (lit "apke") (.fresh tag)) := (List.cons.inj (arguments_of_hit hit)).1
    have safe := PrivateKeys.clearBefore valid .passphrase issued value quiet step (by omega) rules[59].premises[0] (List.getElem_mem ..)
    have off := safe (cls (msg ρ "x1")) (List.mem_singleton_self _)
    rw [same] at off
    have impossible := congrFun off [true]
    change decide (tag = tag) = false at impossible
    simp at impossible

end SecureDrop.SourceKeys
