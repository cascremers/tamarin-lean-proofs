import External.tls13_draft21.Shared.Handshake.Transcript

namespace TLS13Draft21.Finished
open Tamarin.Semantics Transcript

abbrev application (f : String) (xs : List M) : M := .app f xs
abbrev firstKey (hs pre : M) := application "Expand" [hs,pair (.pub "clienthts".toUTF8) (digest pre),.pub "32".toUTF8]
abbrev finKey (hs pre : M) := application "Expand" [firstKey hs pre,
    pair (.pub "fin".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8]
abbrev mac (hs pre : M) := application "hmac" [pair (finKey hs pre) (digest pre)]

open TamarinDyLean in
theorem peel {f : String} {x y : M} {xs ys : List M} (free : freeSym sig f = true)
    (dx : sig.hasSym f (x :: xs).length = true) (dy : sig.hasSym f (y :: ys).length = true)
    (eq : vl sig id (application f (x :: xs)) = vl sig id (application f (y :: ys))) :
    vl sig id x = vl sig id y := by
  unfold application at eq
  rw [vl_app ok.natsyms dx, vl_app ok.natsyms dy, app_of_freeSym sig free,
    app_of_freeSym sig free] at eq
  exact (List.cons.inj (Tamarin.node_inj eq).2).1

open TamarinDyLean in
theorem sameKey {hs hs' pre pre' : M} (h : hs.Built sig) (h' : hs'.Built sig)
    (eq : cls (mac hs pre) = cls (mac hs' pre')) : cls hs = cls hs' := by
  have v := ok.respects inj_id eq
  have a := peel (f := "hmac") (xs := []) (ys := []) rfl rfl rfl v
  have b := peel (f := "pair") (xs := [digest pre]) (ys := [digest pre']) rfl rfl rfl a
  have c := peel (f := "Expand") (xs := [pair (.pub "fin".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8])
    (ys := [pair (.pub "fin".toUTF8) (.pub "0".toUTF8),.pub "32".toUTF8]) rfl rfl rfl b
  have d := peel (f := "Expand") (xs := [pair (.pub "clienthts".toUTF8) (digest pre),.pub "32".toUTF8])
    (ys := [pair (.pub "clienthts".toUTF8) (digest pre'),.pub "32".toUTF8]) rfl rfl rfl c
  exact (vl_eq_iff ok inj_id h h').mp d

def formula (hs pre : TheoryTerm) : TheoryTerm :=
  .app "hmac" [.app "pair" [
    .app "Expand" [.app "Expand" [hs,.app "pair" [.pub "clienthts",.app "h" [pre]],.pub "32"],
        .app "pair" [.pub "fin",.pub "0"],.pub "32"],
    .app "h" [pre]]]

def verify (r : Rule) (hs pre v : TheoryTerm) :=
  v == formula hs pre ||
    (v.declared sig && (formula hs pre).declared sig &&
      r.actions.contains ⟨"Eq",false,[v,formula hs pre]⟩)

def formatted (a : Fact TheoryTerm) (ms pre tag v : TheoryTerm) :=
  let m := Term.app "pair" [pre,.app "pair" [tag,v]]
  let key := Term.app "Expand" [ms,.app "pair" [.pub "rms",.app "h" [m]],.pub "32"]
  a.args[3]? == some (.app "pair" [left (arg a 3),.app "pair" [key,m]])

def action (r : Rule) (a : Fact TheoryTerm) :=
  let m := messages (arg a 3)
  a.name != "RRMS" || r.premises.any (fun p =>
    let hs := arg p 19
    let ms := arg p 20
    (State.raw p).contains (.master hs ms) && hs.declared sig &&
    formatted a ms (left m) (left (right m)) (right (right m)) &&
    verify r hs (left m) (right (right m)))

def check (r : Rule) := State.check r && r.actions.all (action r)

def Accepts (tr : Tr) :=
  ∀ (x y : M), x.Built sig → y.Built sig → ∀ t,
    tr.actionOccursAt (row "Eq" [cls x,cls y]) t → cls x = cls y

def Result (rms m : M) :=
  ∃ (hs pre tag v : M), hs.Built sig ∧ cls m = cls (pair pre (pair tag v)) ∧
    cls v = cls (mac hs pre) ∧ cls rms = cls (expand (derive hs) m)

theorem agree {rms rms' m : M} (a : Result rms m) (b : Result rms' m) :
    cls rms = cls rms' := by
  obtain ⟨x,p,t,v,hx,ea,fa,ka⟩ := a
  obtain ⟨y,q,s,w,hy,eb,fb,kb⟩ := b
  have data := (pairParts (pairParts (ea.symm.trans eb)).2).2
  have key := sameKey hx hy (fa.symm.trans (data.trans fb))
  exact ka.trans ((expandCong (deriveCong key) rfl).trans kb.symm)

variable {rms m peer tid actor who : M} {tr : Tr} {r : Rule} {σ : GSubst FV PV}

private theorem recover {a : Fact TheoryTerm} {hs ms pre tag v : TheoryTerm}
    (admitEq : Accepts tr) (sorted : σ.RespectsSorts sig)
    (events : ∀ b ∈ r.actions, ∃ t, tr.actionOccursAt (b.inst sig.equations σ) t)
    (masterEq : State.Holds ((State.Claim.master hs ms).map (State.inst σ)))
    (decl : hs.declared sig = true)
    (form : formatted a ms pre tag v = true)
    (valid : verify r hs pre v = true)
    (observed : a.inst sig.equations σ = resumption tid actor who peer rms m) :
    Result rms m := by
  have shape := beq_iff_eq.mp form
  have eq : (a.inst sig.equations σ).args[3]? = some (cls (pair peer (pair rms m))) :=
    congrArg (fun f => f.args[3]?) observed
  simp only [Fact.inst,List.getElem?_map] at eq
  rw [shape,Option.map_some,Option.some.injEq] at eq
  simp only [Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil] at eq
  obtain ⟨key,transcript⟩ := pairParts (pairParts eq).2
  refine ⟨hs.inst σ,pre.inst σ,tag.inst σ,v.inst σ,Term.inst_built ok.natsyms sorted _ decl,
    transcript.symm,?_,?_⟩
  · simp only [verify,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at valid
    rcases valid with rfl | ⟨⟨d1,d2⟩,hp⟩
    · simp only [formula,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil]
      rfl
    · obtain ⟨time,event⟩ := events _ hp
      have checked := admitEq _ _ (Term.inst_built ok.natsyms sorted _ d1)
        (Term.inst_built ok.natsyms sorted _ d2) time event
      simp only [formula,Term.inst_app,Term.inst_pub,List.map_cons,List.map_nil] at checked
      exact checked
  · have master : cls (ms.inst σ) = cls (derive (hs.inst σ)) := by
      rw [show cls (derive (hs.inst σ)) = _ from
        Msg.cls_app (E := sig.equations) "Extract" [.pub "0".toUTF8,hs.inst σ]]
      exact masterEq
    exact key.symm.trans (expandCong master transcript)

theorem binding {T : Theory}
    (trace : IsTrace sig (model T).protocolAndDeductionRules tr)
    (admitEq : Accepts tr)
    (checked : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    {t} (seen : tr.actionOccursAt (resumption tid actor who peer rms m) t) :
    Result rms m := by
  let property := fun f : GFact FV PV sig.equations => ∀ c ∈ State.ground f, State.Holds c
  apply Theory.action_invariant (T := model T) trace property
    (fun f => f = resumption tid actor who peer rms m → Result rms m) _ seen rfl
  rintro _ ⟨s,hs,τ,sorted,rfl⟩ events inputs
  have prior : ∀ c ∈ s.premises.flatMap State.raw, State.Holds (c.map (State.inst τ)) := by
    intro c hc
    obtain ⟨f, hf, member⟩ := List.mem_flatMap.mp hc
    apply inputs (f.inst _ τ) (List.mem_map_of_mem hf)
    rw [State.natural]
    exact List.mem_map_of_mem member
  obtain ⟨state,act⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked s hs)
  constructor
  · intro f hf c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    rw [State.natural] at hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact State.sound sorted prior (List.all_eq_true.mp (Bool.and_eq_true_iff.mp state).1 v
      (List.mem_flatMap.mpr ⟨b,hb,hv⟩))
  · intro f hf eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    have name : a.name = "RRMS" := congrArg Fact.name eq
    have data := List.all_eq_true.mp act a ha
    simp only [action,name,bne_self_eq_false,Bool.false_or,List.any_eq_true,
      Bool.and_eq_true,List.contains_iff_mem] at data
    obtain ⟨p,hp,⟨⟨c,decl⟩,form⟩,verified⟩ := data
    exact recover admitEq sorted (r := s) (fun b hb => events _ (List.mem_map_of_mem hb))
      (prior _ (List.mem_flatMap.mpr ⟨p,hp,c⟩)) decl form verified eq

#tamarin_check_axioms binding
#tamarin_check_axioms agree

end TLS13Draft21.Finished
