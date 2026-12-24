import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4ResponderAgreement
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4EventOrder

namespace BP_IBS_4.Signature.Exponent
open Tamarin.Semantics
noncomputable section

theorem commitRAt {ex : Exe} (valid : Valid ex) {a b k : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Responder" "Initiator" k) t) :
    ∃ i σ, Fire ex i R[9] σ ∧ t = timeOf i ∧ cls (V σ "key") = cls k := by
  obtain ⟨ep,found,σ,i,f,time,seen⟩ := Execution.fired_of_action (T := deep) valid commit
  change ep ∈ [(R[8],R[8].actions[7]),(R[9],R[9].actions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  all_goals have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
  · exact (rolesDistinct (fields eq).1).elim
  · exact ⟨i,σ,f,time,(fields (fields eq).2).2⟩

theorem runIAt {ex : Exe} (valid : Valid ex) {a b k : M} {t : Rat}
    (running : Act ex "Running" a b (body "Initiator" "Responder" k) t) :
    ∃ i σ, Fire ex i R[8] σ ∧ t = timeOf i ∧ cls (V σ "Resp") = cls b ∧ cls (kI σ) = cls k := by
  obtain ⟨ep,found,σ,i,f,time,seen⟩ := Execution.fired_of_action (T := deep) valid running
  change ep ∈ [(R[7],R[7].actions[6]),(R[8],R[8].actions[6])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  all_goals have eq := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) seen)
  · exact (rolesDistinct (fields eq).1.symm).elim
  · exact ⟨i,σ,f,time,Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[1]?) seen),(fields (fields eq).2).2⟩

theorem earlierR {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {a b key : M} {t : Rat}
    (commit : Act ex "Commit" a b (body "Responder" "Initiator" key) t)
    (na : NoUser ex (cls a)) (nb : NoUser ex (cls b)) (nm : NoMaster ex) :
    ∃ j, Act ex "Running" b a (body "Initiator" "Responder" key) j ∧ j < t := by
  obtain ⟨i,σ,f,rfl,_⟩ := commitRAt valid commit
  have cut := Theory.admissible_take adm (by decide +kernel) (i+1)
  obtain ⟨small,ok,eq⟩ := cut.1
  have smallCommit : Act small "Commit" a b (body "Responder" "Initiator" key) (timeOf i) := by
    unfold Act; rw [eq]; exact (onPrefix _).mpr ⟨commit,Rat.le_refl⟩
  have lift {fact q} (h : small.trace.actionOccursAt fact q) := (onPrefix _).mp (eq ▸ h)
  obtain ⟨j,hj⟩ := agreedR ok (eq.symm ▸ cut) θ sorts smallCommit
    (fun q h => na q (lift h).1) (fun q h => nb q (lift h).1) (fun q h => nm q (lift h).1)
  obtain ⟨full,le⟩ := lift hj
  refine ⟨j,full,Rat.lt_of_le_of_ne le ?_⟩
  rintro rfl
  obtain ⟨k,τ,g,e,_⟩ := runIAt valid full
  have same : i = k := by unfold timeOf at e; exact Nat.add_right_cancel (show i + 1 = k + 1 by exact_mod_cast e)
  subst k
  have sizes := congrArg (fun gr : GroundRuleInstance FV PV E => gr.actions.length) (f.same.symm.trans g.same)
  exact (by decide : (5 : Nat) ≠ 8) sizes

theorem startR {ex : Exe} (valid : Valid ex) {i σ} (f : Fire ex i R[9] σ) :
    ∃ j τ, Fire ex j R[7] τ ∧ cls (share (F τ "b")) = cls (V σ "resp_share") ∧ cls (kR τ) = cls (V σ "key") := by
  obtain ⟨ep,found,τ,j,_,g,eq⟩ := f.origin valid R[9].premises[0] (.head _)
  change ep ∈ [(R[7],R[7].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,g,Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[6]?) eq),
    Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[9]?) eq)⟩

theorem uniqueR {ex : Exe} (valid : Valid ex) {tag : Nat} {i j σ τ} (f : Fire ex i R[9] σ) (g : Fire ex j R[9] τ)
    (left : cls (V σ "resp_share") = cls (share (.fresh tag)))
    (right : cls (V τ "resp_share") = cls (share (.fresh tag))) : i = j := by
  have once := LinearStages.fresh (T := deep) valid (by decide +kernel) (cls (.fresh tag))
  have one : LinearStages.Single ex "St_Resp_1" (fun args => args[6]? = some (cls (share (.fresh tag)))) := by
    apply LinearStages.transfer (T := deep) valid once
    intro ep found j ρ fire hit
    change ep ∈ [(R[7],R[7].conclusions[1])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨x,hx⟩ := fire.sorted ⟨"b",.fresh⟩
    change F ρ "b" = .fresh x at hx
    change some (cls (share (F ρ "b"))) = some (cls (share (.fresh tag))) at hit
    rw [hx] at hit
    obtain rfl := shareFresh (Option.some.inj hit)
    exact ⟨by decide,R[7].premises[1],.tail _ (.head _),rfl,rfl,congrArg (fun z => [cls z]) hx⟩
  exact LinearStages.unique (T := deep) one f g (p := R[9].premises[0]) (q := R[9].premises[0])
    (.head _) (.head _) rfl rfl rfl rfl (congrArg some left) (congrArg some right)

theorem responderShareOfKey {ex : Exe} (valid : Valid ex) {i j k σ τ ρ} (init : Fire ex i R[8] σ)
    (resp : Fire ex j R[7] τ) (other : Fire ex k R[7] ρ)
    (reply : cls (share (F τ "b")) = cls (V σ "resp_share"))
    (same : cls (kI σ) = cls (kR ρ)) : cls (F τ "b") = cls (F ρ "b") := by
  classical
  apply Classical.byContradiction
  intro diff
  obtain ⟨tag,h⟩ := other.sorted ⟨"b",.fresh⟩
  change F ρ "b" = .fresh tag at h
  let own : Ephemeral ex tag := ⟨k,R[7],ρ,other,by rw [← h]; exact .tail _ (.head _),Or.inr rfl⟩
  obtain ⟨l,υ,start,e⟩ := stateStart valid init
  have oldA : weight tag (cls (F σ "a")) = 0 := by
    rw [← e]; exact separateWeight valid own start "a" (.head _) (by change 2 ≠ 7; decide)
  have oldB : weight tag (cls (F τ "b")) = 0 := by
    obtain ⟨x,hx⟩ := resp.sorted ⟨"b",.fresh⟩
    change F τ "b" = .fresh x at hx
    rw [hx,weightFresh,if_neg]
    rintro rfl
    exact diff (congrArg cls (hx.trans h.symm))
  have newB : weight tag (cls (F ρ "b")) = 1 := by rw [h,weightFresh,if_pos rfl]
  obtain ⟨m,master,pk⟩ := authorityOfI valid init
  have auth := other.premise_invariant valid (session ex) sessionStep R[7].premises[0] (.head _)
  change Auth ex (cls (V ρ "Auth_pk")) at auth
  obtain ⟨n,master',pk'⟩ := auth
  have m0 := masterWeight valid own master
  have n0 := masterWeight valid own master'
  unfold kI kR at same
  rw [keyClass,keyClass,pk,pk',← reply] at same
  have shareEq : cls (share (F τ "b")) = pmQ (cls (F τ "b")) base := (binaryClass _ _ _).symm
  rw [shareEq] at same
  have positive : supports tag (derived (cls (F σ "a")) (pmQ m base) (pmQ (cls (F τ "b")) base)) 0 :=
    (keyIndex ..).mpr ⟨0,(supportedShare ..).mpr oldB.symm,by rw [oldA,m0]; decide⟩
  rw [same] at positive
  obtain ⟨v,hv,idx⟩ := (keyIndex ..).mp positive
  have safe := other.premise_invariant valid (safeFact tag) (flowStep valid own) R[7].premises[2] (.tail _ (.tail _ (.head _)))
  have clean : Clean tag (cls (V ρ "ini_share")) := fun p => safe (false :: p)
  exact (by decide : true ≠ false) (hv.symm.trans ((clean []).2 v (by omega)))

end
end BP_IBS_4.Signature.Exponent
