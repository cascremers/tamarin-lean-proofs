import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.encwrapdecunwrap_can_unwrap_manual.WrapDecHandleStore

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
  | "State_111111111",[h] => (view ex h).Public
  | "State_1111111111",[_,h] => (view ex h).Public
  | "State_11111111111",[_,h,k] => (view ex h).Public ∧ new ex k
  | "State_111111111111",[_,h,k] => (view ex h).Public ∧ new ex k
  | "State_1111111111111",[_,h,k] => (view ex h).Public ∧ new ex k
  | "State_111111211",[l,h] => holding ex (state 19) h l i
  | "State_1111112111",[l,h,v] => setter ex (state 19) i l h (view ex v)
  | "State_11111121111",[l,h,v] => ready ex (state 19) i l h (view ex v)
  | "State_111111211111",[l,h,v] => ready ex (state 19) i l h (view ex v)
  | "State_11111211",[l,h] => holding ex (state 32) h l i
  | "State_111112111",[l,h,v] => setter ex (state 32) i l h (view ex v)
  | "State_1111121111",[l,h,v] => ready ex (state 32) i l h (view ex v)
  | "State_11111211111",[l,h,v] => ready ex (state 32) i l h (view ex v)
  | "State_111121",[_,c] => (view ex c).Public
  | "State_1111211",[_,_,c] => (view ex c).Public
  | "State_11112111",[_,_,c,v] => (view ex c).Public ∧ (att (view ex v) = lit "dec" → key (view ex v) = .dec)
  | "State_111121111",[_,_,c,v] => (view ex c).Public ∧ key (view ex v) = .dec
  | "State_1111211111",[_,_,c,v] => (view ex c).Public ∧ key (view ex v) = .dec
  | "State_11112111111",[_,_,c,v] => (view ex c).Public ∧ key (view ex v) = .dec
  | "State_11121",[_,m] => (view ex m).Public
  | "State_111211",[_,_,m] => (view ex m).Public
  | "State_1112111",[_,_,m,v] => (view ex m).Public ∧ (att (view ex v) = lit "dec" → key (view ex v) = .dec)
  | "State_11121111",[_,_,m,v] => (view ex m).Public ∧ key (view ex v) = .dec
  | "State_111211111",[_,_,m,v] => (view ex m).Public ∧ key (view ex v) = .dec
  | "State_112111",[_,_,_,v] => att (view ex v) = lit "wrap" → key (view ex v) = .wrap
  | "State_1121111",[_,_,_,v] => key (view ex v) = .wrap
  | "State_11211111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ (att (view ex w) = lit "wrap" → key (view ex w) = .wrap)
  | "State_112111111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ key (view ex w) = .wrap
  | "State_1121111111",[_,_,_,v,w] => key (view ex v) = .wrap ∧ key (view ex w) = .wrap
  | "State_121",[_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_1211",[_,_,k,m] => (encrypt (view ex m) (view ex k)).Public
  | "State_12111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ (att (view ex v) = lit "wrap" → key (view ex v) = .wrap)
  | "State_121111",[_,_,k,m,v] => (encrypt (view ex m) (view ex k)).Public ∧ key (view ex v) = .wrap
  | "State_1211111",[_,_,_,m,_] => view ex m = .wrap
  | "State_12111111",[_,_,h,_,m,_] => (view ex h).Public ∧ view ex m = .wrap
  | "State_121111111",[_,_,h,_,m,_] => (view ex h).Public ∧ view ex m = .wrap
  | "State_1211111111",[_,_,h,_,_,_] => (view ex h).Public
  | _,_ => True

def focus (name : String) : Bool :=
  ["Fr","Insert","NewKey","K","Out","In",
    "State_111111111","State_1111111111","State_11111111111","State_111111111111",
    "State_1111111111111","State_111111211","State_1111112111","State_11111121111",
    "State_111111211111","State_11111211","State_111112111","State_1111121111",
    "State_11111211111","State_111121","State_1111211","State_11112111",
    "State_111121111","State_1111211111","State_11112111111","State_11121",
    "State_111211","State_1112111","State_11121111","State_111211111",
    "State_112111","State_1121111","State_11211111","State_112111111",
    "State_1121111111","State_121","State_1211","State_12111",
    "State_121111","State_1211111","State_12111111","State_121111111",
    "State_1211111111"].contains name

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

#handle_step 10 as 10

theorem step11 (_ctx : Context ex) : keeps ex (R 11) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 11).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

#handle_step 11 as 12

#handle_step 12 as 13

#handle_step 13 as 14

theorem step15 (_ctx : Context ex) : keeps ex (R 15) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 15).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    exact first.1

#handle_step 17 as 19

#handle_step 18 as 20

#handle_step 20 as 22

#handle_step 22 as 24

#handle_step 23 as 25

#handle_step 28 as 32

#handle_step 29 as 33

#handle_step 31 as 35

#handle_step 33 as 37

#handle_step 34 as 38

#handle_step 37 as 43

#handle_step 38 as 44

#handle_step 39 as 45

#handle_step 41 as 47

theorem step49 (_ctx : Context ex) : keeps ex (R 49) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 49).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first
  · intro _
    trivial

#handle_step 45 as 51

theorem step52 (_ctx : Context ex) : keeps ex (R 52) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 52).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    change (decrypt (view ex (cls (msg σ "c"))) (key (view ex (cls (msg σ "v"))))).Public
    have eq : key (view ex (cls (msg σ "v"))) = .dec := first.2
    rw [eq]
    exact first.1

#handle_step 50 as 58

#handle_step 51 as 59

#handle_step 52 as 60

#handle_step 54 as 62

#handle_step 56 as 64

theorem step65 (_ctx : Context ex) : keeps ex (R 65) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 65).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    change (encrypt (view ex (cls (msg σ "m"))) (key (view ex (cls (msg σ "v"))))).Public
    have eq : key (view ex (cls (msg σ "v"))) = .dec := first.2
    rw [eq]
    exact first.1

#handle_step 62 as 72

#handle_step 64 as 74

#handle_step 66 as 76

#handle_step 68 as 78

#handle_step 70 as 80

theorem step81 (_ctx : Context ex) : keeps ex (R 81) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 81).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    change (encrypt (key (view ex (cls (msg σ "v2")))) (key (view ex (cls (msg σ "v1"))))).Public
    have eq₁ : key (view ex (cls (msg σ "v1"))) = .wrap := first.1
    have eq₂ : key (view ex (cls (msg σ "v2"))) = .wrap := first.2
    rw [eq₁,eq₂]
    rfl

#handle_step 75 as 88

#handle_step 76 as 89

#handle_step 77 as 90

#handle_step 79 as 92

#handle_step 81 as 94

theorem step96 (ctx : Context ex) : keeps ex (R 96) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 96).premises[0] (.head _)
  have first := pr rfl
  obtain ⟨_,_,fresh⟩ := pre (R 96).premises[1] (.tail _ (.head _))
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact And.intro (ordinary ctx f (cls (msg σ "L_h2")) (.tail _ (.head _)) (by decide +kernel) (fresh rfl)) first

#handle_step 85 as 97

theorem step98 (_ctx : Context ex) : keeps ex (R 98) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 98).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    exact first.1
  · intro _
    exact wrap_row first.2

theorem step99 (_ctx : Context ex) : keeps ex (R 99) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (R 99).premises[0] (.head _)
  have first := pr rfl
  change p ∈ [_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · intro _
    trivial
  · intro _
    exact first

#handle_step 100 as 100

#handle_step 101 as 101

#handle_step 102 as 102

#handle_step 103 as 103

#handle_step 104 as 104

#handle_step 105 as 105

#handle_step 106 as 106

#handle_step 107 as 107

theorem step112 (_ctx : Context ex) : keeps ex (appKRule ⟨"check_rep",2,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"check_rep",2,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact first

theorem step113 (_ctx : Context ex) : keeps ex (appKRule ⟨"get_rep",1,false⟩) := by
  intro i σ f past pre p hp
  obtain ⟨j,ji,pr⟩ := pre (appKRule ⟨"get_rep",1,false⟩).premises[0] (.head _)
  have first := pr rfl
  obtain rfl := List.mem_singleton.mp hp
  · intro _
    exact first

#handle_step 108 as 108

#handle_step 109 as 109

#handle_step 110 as 110

#handle_step 111 as 111

def relevant (r : Rule) := (r.conclusions ++ r.actions).any (fun p => focus p.name)

theorem covered : rules.filter relevant =
  [(R 10),(R 11),(R 12),(R 13),(R 14),
   (R 15),(R 19),(R 20),(R 22),(R 24),
   (R 25),(R 32),(R 33),(R 35),(R 37),
   (R 38),(R 43),(R 44),(R 45),(R 47),
   (R 49),(R 51),(R 52),(R 58),(R 59),
   (R 60),(R 62),(R 64),(R 65),(R 72),
   (R 74),(R 76),(R 78),(R 80),(R 81),
   (R 88),(R 89),(R 90),(R 92),(R 94),
   (R 96),(R 97),(R 98),(R 99),outRule,
   inRule,freshKRule,pubKRule,(appKRule ⟨"pair",2,false⟩),(appKRule ⟨"fst",1,false⟩),
   (appKRule ⟨"snd",1,false⟩),(appKRule ⟨"att",1,false⟩),(appKRule ⟨"check_rep",2,false⟩),(appKRule ⟨"get_rep",1,false⟩),(appKRule ⟨"key",1,false⟩),
   (appKRule ⟨"sdec",2,false⟩),(appKRule ⟨"senc",2,false⟩),freshRule] := by rfl

theorem preserved (ctx : Context ex) {r} (mem : r ∈ rules) : keeps ex r := by
  by_cases h : relevant r = true
  · have sel := List.mem_filter.mpr ⟨mem,h⟩
    rw [covered] at sel
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sel
    rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact step10 ctx
    · exact step11 ctx
    · exact step12 ctx
    · exact step13 ctx
    · exact step14 ctx
    · exact step15 ctx
    · exact step19 ctx
    · exact step20 ctx
    · exact step22 ctx
    · exact step24 ctx
    · exact step25 ctx
    · exact step32 ctx
    · exact step33 ctx
    · exact step35 ctx
    · exact step37 ctx
    · exact step38 ctx
    · exact step43 ctx
    · exact step44 ctx
    · exact step45 ctx
    · exact step47 ctx
    · exact step49 ctx
    · exact step51 ctx
    · exact step52 ctx
    · exact step58 ctx
    · exact step59 ctx
    · exact step60 ctx
    · exact step62 ctx
    · exact step64 ctx
    · exact step65 ctx
    · exact step72 ctx
    · exact step74 ctx
    · exact step76 ctx
    · exact step78 ctx
    · exact step80 ctx
    · exact step81 ctx
    · exact step88 ctx
    · exact step89 ctx
    · exact step90 ctx
    · exact step92 ctx
    · exact step94 ctx
    · exact step96 ctx
    · exact step97 ctx
    · exact step98 ctx
    · exact step99 ctx
    · exact step100 ctx
    · exact step101 ctx
    · exact step102 ctx
    · exact step103 ctx
    · exact step104 ctx
    · exact step105 ctx
    · exact step106 ctx
    · exact step107 ctx
    · exact step112 ctx
    · exact step113 ctx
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
