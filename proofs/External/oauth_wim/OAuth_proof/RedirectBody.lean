import External.oauth_wim.OAuth_proof.RedirectOrder

namespace OAuth.Redirect
open Tamarin.Semantics CausalPredecessor

abbrev empty : Msg FV PV := .app "NoBody" []

private def bodyStates (body : Bool) : List Projection :=
  [("BrowserData",0,13,12),("Browser_Out",0,17,15),("Browser_Send_HTTP",0,15,13),
   ("Browser_Send_HTTP_Post_Ref",0,14,12),("ProcessRedirect",1,19,6),
   ("ProcessRedirectFinish",1,14,6),("ProcessRedirectFragment",1,18,6),("ProcessRedirectOrigin",1,14,6)].map
    fun (name,b,n,k) => cols name ([b,n] ++ if body then [k] else [])

private def source (body : Bool) := cols "Fresh_Redirnonce" (if body then [0,1,2] else [0,1])
private def targets (body : Bool) := [cols "Send_redirnonce" (if body then [0,1,2] else [0,1]),
  cols "Continue_Redir" (if body then [0,3,6] else [0,3])]
private def bodyRoute (body : Bool) : Route := ⟨[source body],bodyStates body,targets body⟩

private def resetAt (i : Nat) (xs : List TheoryTerm) := xs[i]? == some (.app "NoBody" [])

private theorem outsideReset {k : List C} {pos : Nat} {body : C} (atPos : k[pos]? = some body)
    (nonempty : body ≠ cls empty) (raw : List TheoryTerm) (σ : GSubst FV PV)
    (reset : resetAt pos raw = true) : k ≠ raw.map (fun x => (x.inst σ).cls E) := by
  intro eq
  have hr : raw[pos]? = some (.app "NoBody" []) := eq_of_beq reset
  rw [eq,List.getElem?_map,hr] at atPos
  exact nonempty (Option.some.inj atPos.symm)

theorem rootBody {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV E} {t : Rat} (seen : tr.actionOccursAt f t) (b n body : C)
    (plain : Matches (targets false) [b,n] f) (full : Matches (targets true) [b,n,body] f) :
    ∃ (orig dom scheme msg : V) (q : Rat), tr.actionOccursAt
      ⟨"Fresh_Redirnonce",false,[b,n,cls orig,cls dom,cls scheme,cls msg]⟩ q ∧
      (body = cls empty ∨ cls orig = body) := by
  by_cases cleared : body = cls empty
  · obtain ⟨q,s,hs,⟨p,hp,key⟩,_⟩ := Route.sound (bodyRoute false) (by decide +kernel) [b,n] valid seen plain
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨xs,built,rfl⟩ := (source false).arguments T 6 (by intro h; contradiction) (by decide +kernel) valid hs key
    change some [cls (xs 0),cls (xs 1)] = some [b,n] at key
    simp only [Option.some.injEq,List.cons.injEq,and_true] at key
    change tr.actionOccursAt ⟨"Fresh_Redirnonce",false,[cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4),cls (xs 5)]⟩ q at hs
    rw [key.1,key.2] at hs
    exact ⟨⟨xs 2,built 2⟩,⟨xs 3,built 3⟩,⟨xs 4,built 4⟩,⟨xs 5,built 5⟩,q,hs,.inl cleared⟩
  · obtain ⟨q,s,hs,⟨p,hp,key⟩,_⟩ := Route.soundExcept (bodyRoute true) (resetAt 2) (by decide +kernel)
      [b,n,body] (outsideReset (pos := 2) rfl cleared) valid seen full
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨xs,built,rfl⟩ := (source true).arguments T 6 (by intro h; contradiction) (by decide +kernel) valid hs key
    change some [cls (xs 0),cls (xs 1),cls (xs 2)] = some [b,n,body] at key
    simp only [Option.some.injEq,List.cons.injEq,and_true] at key
    change tr.actionOccursAt ⟨"Fresh_Redirnonce",false,[cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4),cls (xs 5)]⟩ q at hs
    rw [key.1,key.2.1] at hs
    exact ⟨⟨xs 2,built 2⟩,⟨xs 3,built 3⟩,⟨xs 4,built 4⟩,⟨xs 5,built 5⟩,q,hs,.inr key.2.2⟩

private def stepOut := cols "Continue_Redir" [0,3,5,6]
private def rootOut := cols "Fresh_Redirnonce" [0,1,5,2]
private def stepIn := cols "Continue_Redir" [0,3,2,6]
private def stepBodyRoute : Route := ⟨[stepOut,rootOut],[
  cols "BrowserData" [0,13,5,12],cols "Browser_Out" [0,17,6,15],
  cols "Browser_Send_HTTP" [0,15,16,13],cols "Browser_Send_HTTP_Post_Ref" [0,14,15,12],
  cols "ProcessRedirect" [1,19,2,6],cols "ProcessRedirectFinish" [1,14,2,6],
  cols "ProcessRedirectFragment" [1,18,2,6],cols "ProcessRedirectOrigin" [1,14,2,6]],[stepIn]⟩

theorem stepBody {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n : C} {d i s o body : V} {d' s' p other : C} {j k : Rat}
    (first : tr.actionOccursAt ⟨"Continue_Redir",false,[b,cls d,cls i,n,cls s,cls o,cls body]⟩ j)
    (second : tr.actionOccursAt ⟨"Continue_Redir",false,[b,d',cls o,n,s',p,other]⟩ k) :
    other = cls body ∨ other = cls empty := by
  by_cases cleared : other = cls empty
  · exact .inr cleared
  have hop : Hop tr b n i o j := ⟨d,s,body,first⟩
  obtain ⟨q,f,hs,⟨v,hv,key⟩,_⟩ := Route.soundExcept stepBodyRoute (resetAt 3) (by decide +kernel)
    [b,n,cls o,other] (outsideReset (pos := 3) rfl cleared) valid second ⟨stepIn,.head _,rfl⟩
  change v ∈ [stepOut,rootOut] at hv
  rcases List.mem_cons.mp hv with rfl | hv
  · obtain ⟨xs,built,rfl⟩ := stepOut.arguments T 7 (by intro h; contradiction) (by decide +kernel) valid hs key
    change some [cls (xs 0),cls (xs 3),cls (xs 5),cls (xs 6)] = some [b,n,cls o,other] at key
    simp only [Option.some.injEq,List.cons.injEq,and_true] at key
    obtain ⟨hb,hn,ho,he⟩ := key
    change tr.actionOccursAt ⟨"Continue_Redir",false,[cls (xs 0),cls (xs 1),cls (xs 2),
      cls (xs 3),cls (xs 4),cls (xs 5),cls (xs 6)]⟩ q at hs
    rw [hb,hn,ho] at hs
    have prior : Hop tr b n ⟨xs 2,built 2⟩ o q := ⟨⟨xs 1,built 1⟩,⟨xs 4,built 4⟩,⟨xs 6,built 6⟩,hs⟩
    obtain rfl := outputTime valid hop prior rfl
    have same := Theory.sameTimeAction valid "Continue_Redir" (by decide +kernel) rfl rfl hs first
    exact .inl (he.symm.trans (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[6]?) same)))
  · obtain rfl := List.mem_singleton.mp hv
    obtain ⟨xs,built,rfl⟩ := rootOut.arguments T 6 (by intro h; contradiction) (by decide +kernel) valid hs key
    change some [cls (xs 0),cls (xs 1),cls (xs 5),cls (xs 2)] = some [b,n,cls o,other] at key
    simp only [Option.some.injEq,List.cons.injEq,and_true] at key
    obtain ⟨hb,hn,ho,_⟩ := key
    change tr.actionOccursAt ⟨"Fresh_Redirnonce",false,[cls (xs 0),cls (xs 1),cls (xs 2),
      cls (xs 3),cls (xs 4),cls (xs 5)]⟩ q at hs
    rw [hb,hn,ho] at hs
    have root : Root tr b n o q := ⟨⟨xs 2,built 2⟩,⟨xs 3,built 3⟩,⟨xs 4,built 4⟩,hs⟩
    exact False.elim (outputNotRoot valid hop root rfl)

theorem emptyAfter {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n : C} {d i s o body d' j s' p other : V} {t u : Rat}
    (first : tr.actionOccursAt ⟨"Continue_Redir",false,[b,cls d,cls i,n,cls s,cls o,cls body]⟩ t)
    (last : tr.actionOccursAt ⟨"Continue_Redir",false,[b,cls d',cls j,n,cls s',cls p,cls other]⟩ u)
    (cleared : cls body = cls empty) (before : t < u) : cls other = cls empty := by
  have a : Hop tr b n i o t := ⟨d,s,body,first⟩
  obtain ⟨k,rfl,_⟩ := last
  rename_i letter
  have finish : tr.actionOccursAt ⟨"Continue_Redir",false,[b,cls d',cls j,n,cls s',cls p,cls other]⟩ (k : Rat) :=
    ⟨k,rfl,letter⟩
  clear letter
  induction k using Nat.strongRecOn generalizing d' j s' p other with
  | ind k ih =>
    have c : Hop tr b n j p k := ⟨d',s',other,finish⟩
    rcases parent valid c with ⟨x,q,prev,hq⟩ | ⟨q,root,_⟩
    · obtain ⟨dd,ss,bb,prior⟩ := prev
      have prev : Hop tr b n x j q := ⟨dd,ss,bb,prior⟩
      have emptyPrev : cls bb = cls empty := by
        rcases Std.lt_trichotomy t q with earlier | eq | later
        · obtain ⟨v,rfl,letter⟩ := prior
          exact ih v (by exact_mod_cast hq) earlier ⟨v,rfl,letter⟩
        · subst q
          have same := Theory.sameTimeAction valid "Continue_Redir" (by decide +kernel) rfl rfl prior first
          exact (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[6]?) same)).trans cleared
        · rcases outsideLink valid prev c a (Ne.symm (Std.ne_of_lt later)) (Std.ne_of_lt before) with h | h
          · exact False.elim (Rat.lt_irrefl (Std.lt_trans later h.1))
          · exact False.elim (Rat.lt_irrefl (Std.lt_trans before h.2))
      rcases stepBody (d := dd) (i := x) (s := ss) (o := j) (body := bb) valid prior finish with eq | eq
      · exact eq.trans emptyPrev
      · exact eq
    · exact False.elim (Rat.not_lt.mpr (firstBefore valid root c a) before)

end OAuth.Redirect
