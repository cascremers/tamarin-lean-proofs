import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4Actions
import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4ExponentFlow

namespace BP_IBS_4.Signature.Secrecy
open Tamarin.Semantics Exponent
noncomputable section

/-- Privately generated protocol scalars have weight -1 and public points
have index 1. Each published share has index 0. Pairing two shares adds their
indices, while an honest key uses three private scalars and two base points. -/
def issued (ex : Exe) (n : Nat) :=
  ∃ (i : Nat) (hi : i < ex.seq.length), ⟨"Fr",false,[cls (.fresh n)]⟩ ∈ ex.seq[i].1.premises ∧ ex.seq[i].1.actions ≠ []

def scalar (ex : Exe) (n : Nat) : Int := by classical exact if issued ex n then -1 else 0
def read (ex : Exe) := (interpretation (scalar ex) 1).onClass (respectsInterpretation _ _)
abbrev Public (ex : Exe) (m : C) := Good (read ex m)
def weight (ex : Exe) (m : C) := (read ex m []).scalar
def has (ex : Exe) (m : C) (i : Int) := (read ex m []).point i = true

theorem allocatedAt {ex : Exe} (valid : Valid ex) {i r σ} (f : Fire ex i r σ) {n}
    (used : ⟨"Fr",false,[cls (.fresh n)]⟩ ∈ (r.inst E σ).premises) : issued ex n ↔ r.actions ≠ [] := by
  constructor
  · rintro ⟨j,hj,h,act⟩
    obtain rfl := ex.fresh_consumers_unique valid
      (fun r hr p hp => bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (show R.all (fun r => r.conclusions.all (·.name != "Fr")) = true by decide +kernel) r hr) p hp))
      _ f.within hj (f.same ▸ used) h
    simpa [f.same,Rule.inst] using act
  · intro nonempty
    exact ⟨i,f.within,f.same ▸ used,by simpa [f.same,Rule.inst] using nonempty⟩

theorem freshWeight {ex : Exe} (valid : Valid ex) {i r σ} (f : Fire ex i r σ) (s : String)
    (used : ⟨"Fr",false,[cls (F σ s)]⟩ ∈ (r.inst E σ).premises) :
    weight ex (cls (F σ s)) = if r.actions.isEmpty then 0 else -1 := by
  classical
  obtain ⟨n,h⟩ := f.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at h
  rw [h] at used ⊢
  change scalar ex n = _
  rw [scalar,propext (allocatedAt valid f used)]
  cases r.actions <;> simp

theorem publicLit (ex : Exe) (s : PV) : Public ex (cls (.pub s)) := by
  intro p
  exact ⟨rfl,fun n h => beq_eq_false_iff_ne.mpr (by omega)⟩
theorem publicPair {ex : Exe} {a b : M} (ha : Public ex (cls a)) (hb : Public ex (cls b)) :
    Public ex (cls (pair a b)) := by
  rintro (_|⟨(_|_),p⟩)
  · exact goodZero []
  · exact ha p
  · exact hb p

theorem sharePublic {ex : Exe} {x : M} (h : weight ex (cls x) = -1) : Public ex (cls (share x)) := by
  intro p
  refine ⟨rfl, fun n hn => ?_⟩
  change ((n - weight ex (cls x)) == 1) = false
  exact beq_eq_false_iff_ne.mpr (by omega)

theorem shareHas {ex : Exe} {x : M} (h : weight ex (cls x) = -1) : has ex (cls (share x)) 0 := by
  change ((0 - weight ex (cls x)) == 1) = true
  rw [h]; decide

theorem hiddenKey {ex : Exe} {ep pk offer : M} (h : weight ex (cls ep) = -1)
    (hp : has ex (cls pk) 0) (ho : has ex (cls offer) 0) : has ex (cls (key ep pk offer)) (-1) := by
  classical
  let v := read ex (cls (.app "pmult" [ep,pk]))
  have left : (v []).point (-1) = true := by
    change (read ex (cls pk) []).point (-1-weight ex (cls ep)) = true
    rw [h]; exact hp
  have right : (read ex (cls offer) []).point 0 = true := ho
  first
    | exact decide_eq_true (show ∃ i j : Int, (v []).point i = true ∧ (read ex (cls offer) []).point j = true ∧ i+j = -1 from ⟨-1,0,left,right,rfl⟩)
    | exact decide_eq_true (show ∃ i j : Int, (read ex (cls offer) []).point i = true ∧ (v []).point j = true ∧ i+j = -1 from ⟨0,-1,right,left,rfl⟩)

abbrev NoAuthority (ex : Exe) := ∀ (k : M), Msg.Built deep.sig k → ∀ t,
  ¬ ex.trace.actionOccursAt ⟨"Reveal",false,[cls (lit "PKG"),cls k]⟩ t

def tracked (ex : Exe) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "K",[x] | "In",[x] | "Out",[x] => Public ex x
  | "IB_MasterPrivateKey",[_,x] => weight ex x = -1
  | "IB_Identity",[_,id,pk,a,_,s] => Public ex id ∧ has ex pk 0 ∧ Public ex a ∧ Public ex s
  | "St_Ini_1",[_,_,pk,_,_,_,x,a] => has ex pk 0 ∧ has ex x 0 ∧ weight ex a = -1
  | _,_ => True

theorem trackedStep {ex : Exe} (valid : Valid ex) (noAuthority : NoAuthority ex)
    {i r σ} (fire : Fire ex i r σ) (mem : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, tracked ex (p.inst E σ))
    (p) (hm : p ∈ r.conclusions ++ r.actions) : tracked ex (p.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28], R[29], R[30],freshRule] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := pre R[0].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0.2.2.2
  · have h0 := pre R[1].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0.2.2.1
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact (noAuthority (V σ "PKG") (fire.sorted ⟨"PKG",.msg⟩) _ ((fire.firingAt valid).action R[2].actions[0] (.head _))).elim
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact freshWeight valid fire "IBMasterPrivateKey" (.head _)
    · exact publicPair (publicLit ex _) (sharePublic (freshWeight valid fire "IBMasterPrivateKey" (.head _)))
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact freshWeight valid fire "IBMasterPrivateKey" (.head _)
    · exact publicPair (publicLit ex _) goodZero
  · have h0 := pre R[5].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,hp⟩ := fire.sorted ⟨"A",.pub⟩
    refine ⟨?_,shareHas h0,goodZero,goodZero⟩
    change Public ex (cls (P σ "A"))
    unfold P; rw [hp]; apply publicLit
  · have h1 := pre R[6].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    · exact publicPair (sharePublic (freshWeight valid fire "a" (.head _))) h1.1
    · exact ⟨h1.2.1,shareHas (freshWeight valid fire "a" (.head _)),freshWeight valid fire "a" (.head _)⟩
  · have h0 := pre R[7].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact publicPair h0.1 (publicPair (sharePublic (freshWeight valid fire "b" (.tail _ (.head _)))) goodZero)
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
  · have h0 := pre R[10].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h0
  · have h0 := pre R[11].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨n,h⟩ := fire.sorted ⟨"x",.fresh⟩
    change F σ "x" = .fresh n at h
    have w := freshWeight valid fire "x" (.head _)
    rw [h] at w
    change Public ex (cls (F σ "x"))
    rw [h]; exact fun _ => ⟨w,fun _ _ => rfl⟩
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,hp⟩ := fire.sorted ⟨"x",.pub⟩
    change Public ex (cls (P σ "x"))
    unfold P; rw [hp]; apply publicLit
  · have h0 := pre R[14].premises[0] (.head _)
    have h1 := pre R[14].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact publicPair h0 h1
  · have h0 := pre R[15].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact fun p => h0 (false :: p)
  · have h0 := pre R[16].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact fun p => h0 (true :: p)
  · have h0 := pre R[17].premises[0] (.head _)
    have h1 := pre R[17].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodShift (Int.le_of_eq (h1 []).1.symm) h0
  · have h0 := pre R[18].premises[0] (.head _)
    have h1 := pre R[18].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodProduct h0 h1
  · have h0 := pre R[19].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodInverse h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodZero
  · have h0 := pre R[22].premises[0] (.head _)
    have h1 := pre R[22].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodShift (Int.le_of_eq (h0 []).1.symm) h1
  · have h0 := pre R[23].premises[0] (.head _)
    have h1 := pre R[23].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact goodPairing h0 h1
  all_goals repeat' first
    | exact (List.not_mem_nil hm).elim
    | obtain rfl | hm := List.mem_cons.mp hm
    | exact True.intro
  all_goals first
    | exact goodZero
    | have h := pre _ (List.Mem.head _); exact h

theorem privateKey {ex : Exe} (valid : Valid ex) (noAuthority : NoAuthority ex) {m : C}
    (secret : has ex m (-1)) (t : Rat) : ¬ex.trace.actionOccursAt ⟨"K",false,[m]⟩ t := by
  intro event
  have known := Execution.valid_action_invariant (T := deep) valid (tracked ex) (trackedStep valid noAuthority) event
  change Public ex m at known
  exact (by decide : true ≠ false) (secret.symm.trans ((known []).2 (-1) (by decide)))

end
end BP_IBS_4.Signature.Secrecy
