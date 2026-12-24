import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceOrigins

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} {k x y s : C} (valid : Valid ex) (adm : Admits ex)

/-- A reader receives a ciphertext under the device's key before consulting
the store. Record the input step so knowledge induction can use its premise. -/
def Read (ex : X) (i : Nat) (s k x y status : C) :=
  ∃ j τ t, j < i ∧ Fire ex j R[37] τ ∧ q τ "s" = s ∧ q τ "sk" = k ∧
    q τ "x" = x ∧ q τ "y" = y ∧ Occ ex "IsIn" [s,status] t

theorem Read.later {st : C} (h : Read ex j s k x y st) (lt : j < i) :
    Read ex i s k x y st := by
  obtain ⟨n,τ,t,lt',h⟩ := h
  exact ⟨n,τ,t,Nat.lt_trans lt' lt,h⟩

include valid in
theorem read38 (f : Fire ex i R[38] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (q σ "status") := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[38].premises[0] (.head _) R[37] R[37].conclusions[0] rfl
  exact ⟨j,τ,time i,lt,g,Option.some.inj (congrArg (·[1]?) same),
    Option.some.inj (congrArg (·[2]?) same),Option.some.inj (congrArg (·[3]?) same),
    Option.some.inj (congrArg (·[4]?) same),(f.firingAt valid).action R[38].actions[0] (.head _)⟩

include valid adm in
theorem read40 (f : Fire ex i R[40] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side false)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[40].premises[0] (.head _) R[38] R[38].conclusions[0] rfl
  have h := (read38 valid g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have status : q τ "status" = q σ "status" := Option.some.inj (congrArg (·[3]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y,status] at h
  have eq : q σ "status" = cls (side false) := pred adm (x := v σ "status") (y := side false)
    (f.sorted ⟨"status",.msg⟩) (side_built _) ((f.firingAt valid).action R[40].actions[0] (.head _))
  rw [eq] at h
  exact h

include valid in
theorem read41 (f : Fire ex i R[41] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (q σ "status") := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[41].premises[0] (.head _) R[38] R[38].conclusions[0] rfl
  have h := (read38 valid g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have status : q τ "status" = q σ "status" := Option.some.inj (congrArg (·[3]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y,status] at h
  exact h

include valid adm in
theorem read46 (f : Fire ex i R[46] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side true)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[46].premises[0] (.head _) R[41] R[41].conclusions[0] rfl
  have h := (read41 valid g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have status : q τ "status" = q σ "status" := Option.some.inj (congrArg (·[3]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y,status] at h
  have eq : q σ "status" = cls (side true) := pred adm (x := v σ "status") (y := side true)
    (f.sorted ⟨"status",.msg⟩) (side_built _) ((f.firingAt valid).action R[46].actions[0] (.head _))
  rw [eq] at h
  exact h

include valid adm in
theorem read42 (f : Fire ex i R[42] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side false)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[42].premises[0] (.head _) R[40] R[40].conclusions[0] rfl
  have h := (read40 valid adm g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y] at h
  exact h

include valid adm in
theorem read43 (f : Fire ex i R[43] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side false)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[43].premises[0] (.head _) R[42] R[42].conclusions[0] rfl
  have h := (read42 valid adm g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y] at h
  exact h

include valid adm in
theorem read48 (f : Fire ex i R[48] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side true)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[48].premises[0] (.head _) R[46] R[46].conclusions[0] rfl
  have h := (read46 valid adm g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y] at h
  exact h

include valid adm in
theorem read49 (f : Fire ex i R[49] σ) :
    Read ex i (q σ "s") (q σ "sk") (q σ "x") (q σ "y") (cls (side true)) := by
  obtain ⟨j,τ,lt,g,same⟩ := prev valid f R[49].premises[0] (.head _) R[48] R[48].conclusions[0] rfl
  have h := (read48 valid adm g).later lt
  have s : q τ "s" = q σ "s" := Option.some.inj (congrArg (·[1]?) same)
  have sk : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[2]?) same)
  have x : q τ "x" = q σ "x" := Option.some.inj (congrArg (·[4]?) same)
  have y : q τ "y" = q σ "y" := Option.some.inj (congrArg (·[5]?) same)
  rw [s,sk,x,y] at h
  exact h

end StatVerif_Security_Device.Device
