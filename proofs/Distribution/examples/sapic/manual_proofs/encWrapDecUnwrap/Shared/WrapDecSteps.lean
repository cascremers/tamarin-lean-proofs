import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.Shared.WrapDecFlow

namespace EncWrapDecUnwrap.Store
open Tamarin.Semantics GroundExecution IndexedBudget
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {ex : Exe}

def condition (ex : Exe) (i : Nat) (g : G) : Prop :=
  match g.name,g.args with
  | "Fr",[x] => ∃ n, x = cls (.fresh n)
  | "Insert",[h,v] => row ex i h (view ex v)
  | "NewKey",[_,k] => new ex k
  | "K",[x] | "Out",[x] | "In",[x] => (view ex x).Public
  | "State_01111111111",[h,_] => (view ex h).Public
  | "State_011111111111",[h,k,_] => (view ex h).Public ∧ new ex k
  | "State_0111111111111",[h,k,_] => (view ex h).Public ∧ new ex k
  | "State_01111111111111",[h,k,_] => (view ex h).Public ∧ new ex k
  | "State_0111111211",[l,h] => holding ex (state 17) h l i
  | "State_01111112111",[l,h,v] => setter ex (state 17) i l h (view ex v)
  | "State_011111121111",[l,h,v] => ready ex (state 17) i l h (view ex v)
  | "State_0111111211111",[l,h,v] => ready ex (state 17) i l h (view ex v)
  | "State_011111211",[l,h] => holding ex (state 28) h l i
  | "State_0111112111",[l,h,v] => setter ex (state 28) i l h (view ex v)
  | "State_01111121111",[l,h,v] => ready ex (state 28) i l h (view ex v)
  | "State_011111211111",[l,h,v] => ready ex (state 28) i l h (view ex v)
  | "State_0111121",[_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_01111211",[_,_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_011112111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ (att (view ex v) = lit "dec" → key (view ex v) = .dec)
  | "State_0111121111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ key (view ex v) = .dec
  | "State_01111211111",[_,_,_,m,_] => (view ex m).Public
  | "State_011112111111",[_,_,_,m,_] => (view ex m).Public
  | "State_011121",[_,m] => (view ex m).Public
  | "State_0111211",[_,_,m] => (view ex m).Public
  | "State_01112111",[_,_,m,v] => (view ex m).Public ∧ (att (view ex v) = lit "dec" → key (view ex v) = .dec)
  | "State_011121111",[_,_,m,v] => (view ex m).Public ∧ key (view ex v) = .dec
  | "State_0111211111",[_,_,m,v] => (view ex m).Public ∧ key (view ex v) = .dec
  | "State_0112111",[_,_,_,v] => att (view ex v) = lit "wrap" → key (view ex v) = .wrap
  | "State_01121111",[_,_,_,v] => key (view ex v) = .wrap
  | "State_011211111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ (att (view ex w) = lit "wrap" → key (view ex w) = .wrap)
  | "State_0112111111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ key (view ex w) = .wrap
  | "State_01121111111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ key (view ex w) = .wrap
  | "State_0121",[_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_01211",[_,_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_012111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ (att (view ex v) = lit "wrap" → key (view ex v) = .wrap)
  | "State_0121111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ key (view ex v) = .wrap
  | "State_01211111",[_,_,_,m,_] => view ex m = .wrap
  | "State_012111111",[_,_,_,_,m,_] => view ex m = .wrap
  | "State_0121111111",[_,_,_,_,m,_] => view ex m = .wrap
  | "State_01211111111",[_,_,_,_,m,_] => view ex m = .wrap
  | "State_012111111111",[_,_,_,_,m,_] => view ex m = .wrap
  | _,_ => True

def focus (name : String) : Bool :=
  ["Fr","Insert","NewKey","K","Out","In",
    "State_01111111111","State_011111111111","State_0111111111111","State_01111111111111",
    "State_0111111211","State_01111112111","State_011111121111","State_0111111211111",
    "State_011111211","State_0111112111","State_01111121111","State_011111211111",
    "State_0111121","State_01111211","State_011112111","State_0111121111",
    "State_01111211111","State_011112111111","State_011121","State_0111211",
    "State_01112111","State_011121111","State_0111211111","State_0112111",
    "State_01121111","State_011211111","State_0112111111","State_01121111111",
    "State_0121","State_01211","State_012111","State_0121111",
    "State_01211111","State_012111111","State_0121111111","State_01211111111",
    "State_012111111111"].contains name

def good (ex : Exe) (i : Nat) (g : G) := focus g.name = true → condition ex i g
def input (ex : Exe) (i : Nat) (r : Rule) (σ : GSubst FV PV) :=
  ∀ p ∈ r.premises, ∃ j < i, good ex j (p.inst E σ)

theorem read_row (ctx : Context ex) {j} (past : Past ex (good ex) j) (h v : V)
    (read : Seen ex "IsIn" [cls h.term,cls v.term] j) :
    ∃ u < j, latest ex (cls h.term) u j ∧ row ex u (cls h.term) (view ex (cls v.term)) := by
  obtain ⟨u,lt,hit,last⟩ := readAt ctx h v read
  exact ⟨u,lt,last,past u lt _ hit rfl⟩

def keeps (ex : Exe) (r : Rule) :=
  ∀ {i σ}, Execution.Fired deep ex i r σ → Past ex (good ex) i → input ex i r σ →
    ∀ p ∈ r.conclusions ++ r.actions, good ex i (p.inst E σ)

theorem step10 (ctx : Context ex) : keeps ex (R 10) := by
  intro i σ f past pre p hp
  obtain ⟨_,_,pr2⟩ := pre (R 10).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact ordinary ctx f (cls (msg σ "h")) (.tail _ (.head _)) (by decide +kernel) second

theorem step11 (ctx : Context ex) : keeps ex (R 11) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 11).premises[0] (.head _)
  have first := pr rfl
  obtain ⟨_,_,pr2⟩ := pre (R 11).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    refine And.intro first ?_
    change new ex (cls (msg σ "k"))
    have gen := (allocated ctx f (cls (msg σ "k")) (.tail _ (.head _))).mpr rfl
    unfold new
    change ∃ n, cls (msg σ "k") = cls (.fresh n) at second
    rw [fresh_view second,ite_eq_left gen]

theorem step12 (_ctx : Context ex) : keeps ex (R 12) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 12).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    exact first.2

theorem step13 (_ctx : Context ex) : keeps ex (R 13) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 13).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    apply initial_row (k := cls (msg σ "k")) _ first.2
    exact ⟨issued_here f _ (.head _) rfl, f.within,_,by rw [f.same]; rfl⟩

theorem step14 (_ctx : Context ex) : keeps ex (R 14) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 14).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first.1
  · intro _
    trivial

theorem step17 (ctx : Context ex) : keeps ex (R 17) := by
  intro i σ f past pre p hp
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    refine ⟨⟨f.within,?_,?_⟩,f.within,((R 17).conclusions[0].inst E σ),?_,rfl,nonce σ f.sorted "lock7",word σ f.sorted "h",rfl,rfl,?_⟩
    · rw [f.same]; exact .tail _ (.head _)
    · rw [f.same]; exact ⟨_,.head _,rfl,rfl⟩
    · rw [f.same]; rfl
    · exact (f.firingAt ctx.valid).action _ (.head _)
  · intro _
    trivial

theorem step18 (ctx : Context ex) : keeps ex (R 18) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 18).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨u,lt,last,entry⟩ := read_row ctx past (word σ f.sorted "h") (word σ f.sorted "v")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact ⟨j,u,i,first,last,ji,lt,Nat.le_refl _,entry.1⟩
  · intro _
    trivial

theorem step20 (ctx : Context ex) : keeps ex (R 20) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 20).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact advance first ji (testAtt ctx (word σ f.sorted "v") "init" ((f.firingAt ctx.valid).action _ (.head _)))
  · intro _
    trivial

theorem step22 (_ctx : Context ex) : keeps ex (R 22) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 22).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact forward first ji
  · intro _
    trivial
  · intro _
    trivial

theorem step23 (ctx : Context ex) : keeps ex (R 23) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 23).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    obtain ⟨x,set,e⟩ := assign first ji (issued_here f (R 23).conclusions[0] (.head _) rfl)
      (pair (keyOf (word σ f.sorted "v")) (.pub "wrap")) ((f.firingAt ctx.valid).action _ (.head _))
    exact wrap_row (asWrap ctx set e)

theorem step28 (ctx : Context ex) : keeps ex (R 28) := by
  intro i σ f past pre p hp
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    refine ⟨⟨f.within,?_,?_⟩,f.within,((R 28).conclusions[0].inst E σ),?_,rfl,nonce σ f.sorted "lock6",word σ f.sorted "h",rfl,rfl,?_⟩
    · rw [f.same]; exact .tail _ (.head _)
    · rw [f.same]; exact ⟨_,.head _,rfl,rfl⟩
    · rw [f.same]; rfl
    · exact (f.firingAt ctx.valid).action _ (.head _)
  · intro _
    trivial

theorem step29 (ctx : Context ex) : keeps ex (R 29) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 29).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨u,lt,last,entry⟩ := read_row ctx past (word σ f.sorted "h") (word σ f.sorted "v")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact ⟨j,u,i,first,last,ji,lt,Nat.le_refl _,entry.1⟩
  · intro _
    trivial

theorem step31 (ctx : Context ex) : keeps ex (R 31) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 31).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact advance first ji (testAtt ctx (word σ f.sorted "v") "init" ((f.firingAt ctx.valid).action _ (.head _)))
  · intro _
    trivial

theorem step33 (_ctx : Context ex) : keeps ex (R 33) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 33).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact forward first ji
  · intro _
    trivial
  · intro _
    trivial

theorem step34 (ctx : Context ex) : keeps ex (R 34) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 34).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    obtain ⟨x,set,e⟩ := assign first ji (issued_here f (R 34).conclusions[0] (.head _) rfl)
      (pair (keyOf (word σ f.sorted "v")) (.pub "dec")) ((f.firingAt ctx.valid).action _ (.head _))
    exact dec_row (asDec set e)

theorem step37 (_ctx : Context ex) : keeps ex (R 37) := by
  intro i σ f past pre p hp
  obtain ⟨_,_,pr2⟩ := pre (R 37).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact And.right second

theorem step38 (_ctx : Context ex) : keeps ex (R 38) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 38).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

theorem step39 (ctx : Context ex) : keeps ex (R 39) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 39).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨_,_,_,entry⟩ := read_row ctx past (word σ f.sorted "h") (word σ f.sorted "v")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact And.intro first entry.2.1
  · intro _
    trivial

theorem step41 (ctx : Context ex) : keeps ex (R 41) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 41).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact And.intro first.1 (first.2 (testAtt ctx (word σ f.sorted "v") "dec" ((f.firingAt ctx.valid).action _ (.head _))))
  · intro _
    trivial

theorem step43 (ctx : Context ex) : keeps ex (R 43) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 43).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    have eq := testKey ctx (word σ f.sorted "v") (word σ f.sorted "k") ((f.firingAt ctx.valid).action _ (.head _))
    exact plain_of_dec first.1 (eq.symm.trans first.2)
  · intro _
    trivial

theorem step45 (_ctx : Context ex) : keeps ex (R 45) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 45).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step46 (_ctx : Context ex) : keeps ex (R 46) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 46).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

theorem step50 (_ctx : Context ex) : keeps ex (R 50) := by
  intro i σ f past pre p hp
  obtain ⟨_,_,pr2⟩ := pre (R 50).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact And.right second

theorem step51 (_ctx : Context ex) : keeps ex (R 51) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 51).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

theorem step52 (ctx : Context ex) : keeps ex (R 52) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 52).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨_,_,_,entry⟩ := read_row ctx past (word σ f.sorted "h") (word σ f.sorted "v")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact And.intro first entry.2.1
  · intro _
    trivial

theorem step54 (ctx : Context ex) : keeps ex (R 54) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 54).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact And.intro first.1 (first.2 (testAtt ctx (word σ f.sorted "v") "dec" ((f.firingAt ctx.valid).action _ (.head _))))
  · intro _
    trivial

theorem step56 (_ctx : Context ex) : keeps ex (R 56) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 56).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step57 (_ctx : Context ex) : keeps ex (R 57) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 57).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    change (encrypt (view ex (cls (msg σ "m"))) (key (view ex (cls (msg σ "v"))))).Public
    have eq : key (view ex (cls (msg σ "v"))) = .dec := first.2
    rw [eq]
    exact first.1
  · intro _
    trivial

theorem step62 (ctx : Context ex) : keeps ex (R 62) := by
  intro i σ f past pre p hp
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨_,_,_,entry⟩ := read_row ctx past (word σ f.sorted "h1") (word σ f.sorted "v1")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact entry.2.2
  · intro _
    trivial

theorem step64 (ctx : Context ex) : keeps ex (R 64) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 64).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first (testAtt ctx (word σ f.sorted "v1") "wrap" ((f.firingAt ctx.valid).action _ (.head _)))
  · intro _
    trivial

theorem step66 (ctx : Context ex) : keeps ex (R 66) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 66).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨_,_,_,entry⟩ := read_row ctx past (word σ f.sorted "h2") (word σ f.sorted "v2")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact And.intro first entry.2.2
  · intro _
    trivial

theorem step68 (ctx : Context ex) : keeps ex (R 68) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 68).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact And.intro first.1 (first.2 (testAtt ctx (word σ f.sorted "v2") "wrap" ((f.firingAt ctx.valid).action _ (.head _))))
  · intro _
    trivial

theorem step70 (_ctx : Context ex) : keeps ex (R 70) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 70).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step71 (_ctx : Context ex) : keeps ex (R 71) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 71).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    change (encrypt (key (view ex (cls (msg σ "v2")))) (key (view ex (cls (msg σ "v1"))))).Public
    have eq₁ : key (view ex (cls (msg σ "v1"))) = .wrap := first.1
    have eq₂ : key (view ex (cls (msg σ "v2"))) = .wrap := first.2
    rw [eq₁,eq₂]
    rfl
  · intro _
    trivial

theorem step75 (_ctx : Context ex) : keeps ex (R 75) := by
  intro i σ f past pre p hp
  obtain ⟨_,_,pr2⟩ := pre (R 75).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact And.right second

theorem step76 (_ctx : Context ex) : keeps ex (R 76) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 76).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

theorem step77 (ctx : Context ex) : keeps ex (R 77) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 77).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    obtain ⟨_,_,_,entry⟩ := read_row ctx past (word σ f.sorted "h") (word σ f.sorted "v")
      ((f.firingAt ctx.valid).action _ (.head _))
    exact And.intro first entry.2.2
  · intro _
    trivial

theorem step79 (ctx : Context ex) : keeps ex (R 79) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 79).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact And.intro first.1 (first.2 (testAtt ctx (word σ f.sorted "v") "wrap" ((f.firingAt ctx.valid).action _ (.head _))))
  · intro _
    trivial

theorem step81 (ctx : Context ex) : keeps ex (R 81) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 81).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    have eq := testKey ctx (word σ f.sorted "v") (word σ f.sorted "k") ((f.firingAt ctx.valid).action _ (.head _))
    exact wrap_of_wrap first.1 (eq.symm.trans first.2)
  · intro _
    trivial

theorem step83 (_ctx : Context ex) : keeps ex (R 83) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 83).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact first

theorem step84 (_ctx : Context ex) : keeps ex (R 84) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 84).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step85 (_ctx : Context ex) : keeps ex (R 85) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 85).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step86 (_ctx : Context ex) : keeps ex (R 86) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 86).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro _
    exact first
  · intro _
    trivial
  · intro _
    trivial

theorem step87 (_ctx : Context ex) : keeps ex (R 87) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 87).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    exact wrap_row first

theorem step100 (_ctx : Context ex) : keeps ex outRule := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre outRule.premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact first

theorem step101 (_ctx : Context ex) : keeps ex inRule := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre inRule.premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    exact first

theorem step102 (ctx : Context ex) : keeps ex freshKRule := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre freshKRule.premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact ordinary ctx f (cls (σ ⟨"x",.fresh⟩)) (.head _) (by decide +kernel) first

theorem step103 (_ctx : Context ex) : keeps ex pubKRule := by
  intro i σ f past pre p hp
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    obtain ⟨p,h⟩ := f.sorted ⟨"x",.pub⟩
    change (view ex (cls (σ ⟨"x",.pub⟩))).Public
    rw [h]; trivial

theorem step104 (_ctx : Context ex) : keeps ex (appKRule ⟨"pair",2,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"pair",2,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain ⟨_,_,pr2⟩ := pre (appKRule ⟨"pair",2,false⟩).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact And.intro first second

theorem step105 (_ctx : Context ex) : keeps ex (appKRule ⟨"fst",1,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"fst",1,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact key_ok first

theorem step106 (_ctx : Context ex) : keeps ex (appKRule ⟨"snd",1,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"snd",1,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact att_ok first

theorem step107 (_ctx : Context ex) : keeps ex (appKRule ⟨"att",1,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"att",1,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact att_ok first

theorem step108 (_ctx : Context ex) : keeps ex (appKRule ⟨"key",1,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"key",1,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact key_ok first

theorem step109 (_ctx : Context ex) : keeps ex (appKRule ⟨"sdec",2,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"sdec",2,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain ⟨_,_,pr2⟩ := pre (appKRule ⟨"sdec",2,false⟩).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact dec_ok first second

theorem step110 (_ctx : Context ex) : keeps ex (appKRule ⟨"senc",2,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"senc",2,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain ⟨_,_,pr2⟩ := pre (appKRule ⟨"senc",2,false⟩).premises[1] (.tail _ (.head _))
  have second := pr2 rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact enc_ok first second

theorem step111 (_ctx : Context ex) : keeps ex freshRule := by
  intro i σ f past pre p hp
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    obtain ⟨n,h⟩ := f.sorted ⟨"x",.fresh⟩
    exact ⟨n,congrArg cls h⟩

def relevant (r : Rule) := (r.conclusions ++ r.actions).any (fun p => focus p.name)

theorem covered : rules.filter relevant =
  [(R 10),(R 11),(R 12),(R 13),(R 14),
   (R 17),(R 18),(R 20),(R 22),(R 23),
   (R 28),(R 29),(R 31),(R 33),(R 34),
   (R 37),(R 38),(R 39),(R 41),(R 43),
   (R 45),(R 46),(R 50),(R 51),(R 52),
   (R 54),(R 56),(R 57),(R 62),(R 64),
   (R 66),(R 68),(R 70),(R 71),(R 75),
   (R 76),(R 77),(R 79),(R 81),(R 83),
   (R 84),(R 85),(R 86),(R 87),outRule,
   inRule,freshKRule,pubKRule,(appKRule ⟨"pair",2,false⟩),(appKRule ⟨"fst",1,false⟩),
   (appKRule ⟨"snd",1,false⟩),(appKRule ⟨"att",1,false⟩),(appKRule ⟨"key",1,false⟩),(appKRule ⟨"sdec",2,false⟩),(appKRule ⟨"senc",2,false⟩),
   freshRule] := by rfl

theorem preserved (ctx : Context ex) {r} (mem : r ∈ rules) : keeps ex r := by
  by_cases h : relevant r = true
  · have sel := List.mem_filter.mpr ⟨mem,h⟩
    rw [covered] at sel
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sel
    rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact step10 ctx
    · exact step11 ctx
    · exact step12 ctx
    · exact step13 ctx
    · exact step14 ctx
    · exact step17 ctx
    · exact step18 ctx
    · exact step20 ctx
    · exact step22 ctx
    · exact step23 ctx
    · exact step28 ctx
    · exact step29 ctx
    · exact step31 ctx
    · exact step33 ctx
    · exact step34 ctx
    · exact step37 ctx
    · exact step38 ctx
    · exact step39 ctx
    · exact step41 ctx
    · exact step43 ctx
    · exact step45 ctx
    · exact step46 ctx
    · exact step50 ctx
    · exact step51 ctx
    · exact step52 ctx
    · exact step54 ctx
    · exact step56 ctx
    · exact step57 ctx
    · exact step62 ctx
    · exact step64 ctx
    · exact step66 ctx
    · exact step68 ctx
    · exact step70 ctx
    · exact step71 ctx
    · exact step75 ctx
    · exact step76 ctx
    · exact step77 ctx
    · exact step79 ctx
    · exact step81 ctx
    · exact step83 ctx
    · exact step84 ctx
    · exact step85 ctx
    · exact step86 ctx
    · exact step87 ctx
    · exact step100 ctx
    · exact step101 ctx
    · exact step102 ctx
    · exact step103 ctx
    · exact step104 ctx
    · exact step105 ctx
    · exact step106 ctx
    · exact step107 ctx
    · exact step108 ctx
    · exact step109 ctx
    · exact step110 ctx
    · exact step111 ctx
  · intro _ _ _ p hp focused
    exact False.elim (h (List.any_eq_true.mpr ⟨p,hp,focused⟩))

theorem safe (ctx : Context ex) {x y i j} (created : Seen ex "NewKey" [x,y] i) (known : Seen ex "K" [y] j) : False := by
  have inv := trace_induction ctx.valid (good ex) (fun f mem => preserved ctx mem f)
  exact hidden (ex := ex) (x := y) (inv i _ created rfl) (inv j _ known rfl)

end EncWrapDecUnwrap.Store
