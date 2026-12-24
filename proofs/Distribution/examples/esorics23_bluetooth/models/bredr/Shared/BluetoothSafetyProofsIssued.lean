import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsOrigin

namespace Bluetooth.Contents
open Tamarin.Semantics Exposure
open Classical
noncomputable section

abbrev pub (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev msg (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev fr (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev sub (σ : GS) (s : String) := cls (msg σ s)
abbrev addr (σ : GS) (s : String) := cls (pub σ s)
abbrev nonce (σ : GS) (s : String) := cls (fr σ s)
abbrev key (k i r a b : M) : M := .app "f2" [k,i,r,literal "bredr",a,b]
abbrev keyI (σ : GS) := key (msg σ "dh") (fr σ "ni") (msg σ "nr") (pub σ "idI") (pub σ "idR")
abbrev keyR (σ : GS) := key (msg σ "dh") (msg σ "ni") (fr σ "nr") (pub σ "idI") (pub σ "idR")
abbrev digest (k a b c d e g : Q) : Tag := .mac k (pair a (pair b (pair c (pair d (pair e g)))))
abbrev sentI (σ : GS) := digest (sub σ "dh") (nonce σ "ni") (sub σ "nr") (sub σ "rr")
  (addr σ "capI") (addr σ "idI") (addr σ "idR")
abbrev sentR (σ : GS) := digest (sub σ "dh") (nonce σ "nr") (sub σ "ni") (sub σ "ri")
  (addr σ "capR") (addr σ "idR") (addr σ "idI")
abbrev needI (σ : GS) := digest (sub σ "dh") (sub σ "nr") (nonce σ "ni") (sub σ "ri")
  (addr σ "capR") (addr σ "idR") (addr σ "idI")
abbrev needR (σ : GS) := digest (sub σ "dh") (sub σ "ni") (nonce σ "nr") (sub σ "rr")
  (addr σ "capI") (addr σ "idI") (addr σ "idR")

inductive Issued (s : Reading) (ex : Ex) : Tag → Prop
  | initMAC {i σ} (fire : Fire s ex i (rf 27) σ) : Issued s ex (sentI σ)
  | respMAC {i σ} (fire : Fire s ex i (rf 29) σ) : Issued s ex (sentR σ)
  | initMsg {i σ} (fire : Fire s ex i (rf 30) σ) :
      Issued s ex (.cipher (cls (literal "init")) (cls (keyI σ)))
  | respMsg {i σ} (fire : Fire s ex i (rf 31) σ) :
      Issued s ex (.cipher (cls (literal "resp")) (cls (keyR σ)))

variable {s : Reading} {ex : Ex} {t : Tag} {i : Nat} {r : Rule} {σ : GS}

theorem clearPub (hidden : Protected ex t) (fire : Fire s ex i r σ) (x : String) :
    bits t (cls (pub σ x)) = clear := by
  obtain ⟨p,hp⟩ := fire.sorted ⟨x,.pub⟩
  unfold pub
  rw [hp]
  exact clearFlag hidden (.pub p) (fun h => h)

theorem clearFresh (hidden : Protected ex t) (fire : Fire s ex i r σ) (x : String) :
    bits t (cls (fr σ x)) = clear := by
  obtain ⟨p,hp⟩ := fire.sorted ⟨x,.fresh⟩
  unfold fr
  rw [hp]
  exact clearFlag hidden (.fresh p) (fun h => h)

theorem seenMAC {k a b c d e g : M} (bad : bits t (cls (.app "f3" [k,a,b,c,d,e,g])) ≠ clear) :
    t = digest (cls k) (cls a) (cls b) (cls c) (cls d) (cls e) (cls g) := by
  rw [app] at bad
  exact Classical.byContradiction (fun h => bad (flag_clear.mpr h))

theorem seenCipher {body k : M} (bad : bits t (cls (.app "senc" [body,k])) ≠ clear)
    (clean : bits t (cls body) = clear) : t = .cipher (cls body) (cls k) := by
  rw [app] at bad
  change branch (bits t (cls body)) (flag (t = .cipher (cls body) (cls k))) ≠ clear at bad
  apply Classical.byContradiction
  intro h
  rw [clean,flag_clear.mpr h] at bad
  exact bad branch_clear

theorem clearSingle {name : String} {x : M} {b : Bool} (clean : bits t (cls x) = clear) :
    Clear t ⟨name,b,[cls x]⟩ := by
  intro _ y h
  obtain rfl := List.mem_singleton.mp h
  exact clean

abbrev ncRules := BluetoothClassicPairing_SecNCSecNC.deep.rules
abbrev outputs := [((rf 0),(rf 0).conclusions[1]),((rf 7),(rf 7).conclusions[1]),
  ((rf 10),(rf 10).conclusions[1]),((rf 12),(rf 12).conclusions[0]),
  ((rf 13),(rf 13).conclusions[0])]
abbrev finishOutputs := [((rf 27),(rf 27).conclusions[1]),((rf 29),(rf 29).conclusions[1]),
  ((rf 30),(rf 30).conclusions[1]),((rf 31),(rf 31).conclusions[1])]
abbrev ncOutputs := [(ncRules[12],ncRules[12].conclusions[1]),(ncRules[13],ncRules[13].conclusions[3]),
  (ncRules[15],ncRules[15].conclusions[1])]
abbrev oobOutputs := [((rf 20),(rf 20).conclusions[1]),((rf 26),(rf 26).conclusions[1])]

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem issued (valid : Valid s ex) (hidden : Protected ex t) (out : Emitted s ex t) :
    Issued s ex t := by
  obtain ⟨i,r,σ,fire,mem,p,hp,name,bad⟩ := out
  have producer : (r,p) ∈ s.theory.producers "Out" :=
    List.mem_flatMap.mpr ⟨r,List.mem_append_left _ (List.mem_append_left _ mem),List.mem_map.mpr
      ⟨p,List.mem_filter.mpr ⟨hp,by simp [name]⟩,rfl⟩⟩
  have choices : s.theory.producers "Out" = outputs ++
      (match s with | .nc => ncOutputs | _ => oobOutputs) ++ finishOutputs := by cases s <;> rfl
  rw [choices] at producer
  rcases List.mem_append.mp producer with earlier | final
  · rcases List.mem_append.mp earlier with common | modes
    · simp only [outputs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at common
      rcases common with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have clean : bits t (cls (.app "pair" [pub σ "id",pub σ "cap"])) = clear := by
          rw [app]
          change branch (bits t (cls (pub σ "id"))) (bits t (cls (pub σ "cap"))) = clear
          rw [clearPub hidden fire "id",clearPub hidden fire "cap",branch_clear]
        exact (bad (clearSingle clean)).elim
      · have clearG := clearFlag hidden (.pub "g".toUTF8) (fun h => h)
        have clean : branch (flag (t = .pub "g".toUTF8)) (flag (t = .pub "g".toUTF8)) = clear := by
          rw [clearG,branch_clear]
        exact (bad (clearSingle (x := ((rf 7).conclusions[1].args[0]).inst σ) clean)).elim
      · have clearG := clearFlag hidden (.pub "g".toUTF8) (fun h => h)
        have clean : branch (flag (t = .pub "g".toUTF8)) (flag (t = .pub "g".toUTF8)) = clear := by
          rw [clearG,branch_clear]
        exact (bad (clearSingle (x := ((rf 10).conclusions[1].args[0]).inst σ) clean)).elim
      · obtain ⟨ep,found,_⟩ := fire.origin valid (rf 12).premises[0] (.head _)
        have empty : s.theory.producers "LowEntropyf1" = [] := by cases s <;> rfl
        change ep ∈ s.theory.producers "LowEntropyf1" at found
        rw [empty] at found
        contradiction
      · obtain ⟨ep,found,_⟩ := fire.origin valid (rf 13).premises[0] (.head _)
        have empty : s.theory.producers "LowEntropy" = [] := by cases s <;> rfl
        change ep ∈ s.theory.producers "LowEntropy" at found
        rw [empty] at found
        contradiction
    · have choices' : (r,p) ∈ ncOutputs ∨ (r,p) ∈ oobOutputs := by
        cases s <;> first | exact .inl modes | exact .inr modes
      simp only [ncOutputs,oobOutputs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at choices'
      rcases choices' with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have clean : bits t (cls (.app "f1" [msg σ "pkR",msg σ "pkI",fr σ "nr",literal "0"])) = clear := by
          rw [app]
          change flag (t = .mac (nonce σ "nr") (pair (sub σ "pkR") (pair (sub σ "pkI") (cls (literal "0"))))) = clear
          apply clearFlag hidden
          intro h
          obtain ⟨n,value⟩ := fire.sorted ⟨"nr",.fresh⟩
          apply h
          unfold nonce fr
          rw [value]
          have alloc := Bluetooth.DH.allocated
            (T := s.theory) (ex := ex)
            (C := ⟨Bluetooth.DH.Bredr.sound,by cases s <;> decide +kernel,rfl⟩)
            valid fire "nr" (.tail _ (.head _))
          unfold Bluetooth.DH.observation at alloc
          rw [value] at alloc
          change Bluetooth.DH.Public ((Bluetooth.DH.model (Bluetooth.DH.selected ex)).eval (.fresh n))
          rw [alloc]
          exact Bluetooth.DH.publicScalar
        exact (bad (clearSingle clean)).elim
      · exact (bad (clearSingle (clearFresh hidden fire "nr"))).elim
      · exact (bad (clearSingle (clearFresh hidden fire "ni"))).elim
      · exact (bad (clearSingle (clearFresh hidden fire "ni"))).elim
      · exact (bad (clearSingle (clearFresh hidden fire "nr"))).elim
  · simp only [finishOutputs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at final
    rcases final with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hit : t = sentI σ := seenMAC (fun eq => bad (clearSingle eq))
      exact hit.symm ▸ Issued.initMAC fire
    · have hit : t = sentR σ := seenMAC (fun eq => bad (clearSingle eq))
      exact hit.symm ▸ Issued.respMAC fire
    · have hit : t = .cipher (cls (literal "init")) (cls (keyI σ)) :=
        seenCipher (fun eq => bad (clearSingle eq)) (clearFlag hidden (.pub "init".toUTF8) (fun h => h))
      exact hit.symm ▸ Issued.initMsg fire
    · have hit : t = .cipher (cls (literal "resp")) (cls (keyR σ)) :=
        seenCipher (fun eq => bad (clearSingle eq)) (clearFlag hidden (.pub "resp".toUTF8) (fun h => h))
      exact hit.symm ▸ Issued.respMsg fire

end
end Bluetooth.Contents
