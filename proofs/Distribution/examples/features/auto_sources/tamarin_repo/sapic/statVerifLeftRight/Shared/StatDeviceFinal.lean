import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right.ReplayModel
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceKnowledge
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceLocks

namespace StatVerif_Security_Device
open Tamarin.Semantics Device
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem known_side {ex : X} (valid : Valid ex) (adm : Admits ex)
    {s k : C} (c : Cell ex s k) {b x t} (h : Issued ex b x k)
    (event : Occ ex "K" [x] t) : ∃ w, Ins ex s (cls (side b)) w := by
  obtain ⟨n,rfl,_⟩ := c.key_allocated valid
  obtain ⟨m,rfl,_⟩ := h.fresh valid
  apply Classical.byContradiction
  intro quiet
  have sec : Protected ex ⟨n,m,b⟩ s := ⟨c,h,fun u hu => quiet ⟨u,hu⟩⟩
  exact sec.unknown valid adm event

theorem Device.exclusive_secret : secrecy := by
  intro tr adm θ _
  rintro ⟨x,_,y,_,t,u,w,exclusive,left,right⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) valid exclusive
  change ep ∈ [(R[59],R[59].actions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have cell := cell_origin valid (s := q σ "s") (k := q σ "sk") f R[59].premises[0] (.head _) rfl
  have held : Occ ex "K" [cls x] u := left
  have held' : Occ ex "K" [cls y] w := right
  have lm : q σ "lm" = cls x := Option.some.inj (congrArg (fun z : F => z.args[0]?) eq)
  have rm : q σ "rm" = cls y := Option.some.inj (congrArg (fun z : F => z.args[1]?) eq)
  rw [← lm] at held
  rw [← rm] at held'
  obtain ⟨_,l⟩ := known_side valid adm.2 cell (user valid f false) held
  obtain ⟨_,r⟩ := known_side valid adm.2 cell (user valid f true) held'
  exact only_one valid adm.2 l r

end StatVerif_Security_Device
