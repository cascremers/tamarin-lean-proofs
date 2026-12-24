import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceBase

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} {r : Rule} (valid : Valid ex) (adm : Admits ex)

def ReadInit (ex : X) (s : C) (t : Rat) : Prop :=
  ∃ u, Ins ex s (cls (lit "init")) u ∧ u < t ∧
    ∀ w y, (y : M).Built T.sig → Ins ex s (cls y) w → w < u ∨ w = u ∨ t < w

/-- A successful write has a unique fresh lock and input. Its successful
initial-status lookup precedes the write and follows acquisition. -/
def Section (ex : X) (s a : C) (w : Rat) :=
  ∃ i j σ τ t, Fire ex i R[13] σ ∧ Fire ex j R[14] τ ∧
    q σ "s" = s ∧ lock σ = lock τ ∧ q τ "req" = a ∧
    time i < t ∧ t < w ∧ ReadInit ex s t

theorem earlier {i j : Nat} (h : i < j) : time i < time j := by
  unfold time
  exact_mod_cast Nat.succ_lt_succ h

include valid adm in
theorem init_guard (f : Fire ex i R[17] σ) :
    Section ex (q σ "s") (q σ "req") (time i) := by
  obtain ⟨j,ρ,ji,read,e⟩ := prev valid f R[17].premises[0] (.head _) R[15] R[15].conclusions[0] rfl
  obtain ⟨k,τ,kj,input,d⟩ := prev valid read R[15].premises[0] (.head _) R[14] R[14].conclusions[0] rfl
  obtain ⟨l,υ,lk,take,h⟩ := prev valid input R[14].premises[0] (.head _) R[13] R[13].conclusions[0] rfl
  have st : q ρ "status" = q σ "status" := Option.some.inj (congrArg (·[4]?) e)
  have ss : q ρ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) e)
  have sr : q ρ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) e)
  have ts : q τ "s" = q ρ "s" := Option.some.inj (congrArg (·[2]?) d)
  have tr : q τ "req" = q ρ "req" := Option.some.inj (congrArg (·[1]?) d)
  have us : q υ "s" = q τ "s" := Option.some.inj (congrArg (·[1]?) h)
  have ul : lock υ = lock τ := Option.some.inj (congrArg (·[0]?) h)
  have eq := pred adm (x := v σ "status") (y := lit "init") (f.sorted ⟨"status",.msg⟩) (.pub _)
    ((f.firingAt valid).action R[17].actions[0] (.head _))
  have event : Occ ex "IsIn" [q ρ "s",q ρ "status"] (time j) :=
    (read.firingAt valid).action R[15].actions[0] (.head _)
  have init : q ρ "status" = cls (lit "init") := st.trans eq
  rw [ss,init] at event
  exact ⟨l,k,υ,τ,time j,take,input,us.trans (ts.trans ss),ul,tr.trans sr,
    earlier (Nat.lt_trans lk kj),earlier ji,
    lookup adm (s := v σ "s") (a := lit "init") (f.sorted ⟨"s",.msg⟩) (.pub _) event⟩

theorem Section.later {s a b c : C} {t u : Rat} (h : Section ex s a t)
    (hs : s = b) (ha : a = c) (lt : t < u) : Section ex b c u := by
  subst b c
  obtain ⟨i,j,σ,τ,z,f,g,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨i,j,σ,τ,z,f,g,h1,h2,h3,h4,Std.lt_trans h5 lt,h6⟩

include valid adm in
theorem stage19 (f : Fire ex i R[19] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "left") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[19].premises[0] (.head _) R[17] R[17].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := init_guard valid adm g
  exact ⟨h.later s req (earlier lt),pred adm (x := v σ "req") (y := lit "left")
    (f.sorted ⟨"req",.msg⟩) (.pub _) ((f.firingAt valid).action R[19].actions[0] (.head _))⟩

include valid adm in
theorem stage20 (f : Fire ex i R[20] σ) :
    Section ex (q σ "s") (q σ "req") (time i) := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[20].premises[0] (.head _) R[17] R[17].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := init_guard valid adm g
  exact h.later s req (earlier lt)

include valid adm in
theorem stage25 (f : Fire ex i R[25] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "right") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[25].premises[0] (.head _) R[20] R[20].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := stage20 valid adm g
  exact ⟨h.later s req (earlier lt),pred adm (x := v σ "req") (y := lit "right")
    (f.sorted ⟨"req",.msg⟩) (.pub _) ((f.firingAt valid).action R[25].actions[0] (.head _))⟩

include valid adm in
theorem stage21 (f : Fire ex i R[21] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "left") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[21].premises[0] (.head _) R[19] R[19].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := stage19 valid adm g
  exact ⟨h.1.later s req (earlier lt),req.symm.trans h.2⟩

include valid adm in
theorem stage27 (f : Fire ex i R[27] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "right") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[27].premises[0] (.head _) R[25] R[25].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := stage25 valid adm g
  exact ⟨h.1.later s req (earlier lt),req.symm.trans h.2⟩

include valid adm in
theorem stage22 (f : Fire ex i R[22] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "left") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[22].premises[0] (.head _) R[21] R[21].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := stage21 valid adm g
  exact ⟨h.1.later s req (earlier lt),req.symm.trans h.2⟩

include valid adm in
theorem stage28 (f : Fire ex i R[28] σ) :
    Section ex (q σ "s") (q σ "req") (time i) ∧ q σ "req" = cls (lit "right") := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f R[28].premises[0] (.head _) R[27] R[27].conclusions[0] rfl
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[2]?) eq)
  have req : q τ "req" = q σ "req" := Option.some.inj (congrArg (·[1]?) eq)
  have h := stage27 valid adm g
  exact ⟨h.1.later s req (earlier lt),req.symm.trans h.2⟩

end StatVerif_Security_Device.Device
