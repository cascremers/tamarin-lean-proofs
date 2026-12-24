import External.oauth_wim.OAuth_proof.secrecyOfCredentials

namespace OAuth.exec307Attack
open Tamarin.Semantics GroundExecution Redirect

theorem refutation : ¬ OAuth.exec307Attack := by
  rintro ⟨tr,adm,holds⟩
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  obtain ⟨⟨⟨witness, _⟩, browsersClean⟩, _⟩ := holds θ env.sorted
  obtain ⟨login,hl,browser,hb,domain,hd,i,j,⟨known,registered⟩,serverClean⟩ := witness
  rcases OAuth.secrecyOfCredentials.proof tr adm θ env.sorted login hl domain hd browser hb j i
      ⟨registered,known⟩ with corrupt | ⟨t,event⟩
  · exact serverClean corrupt
  · exact browsersClean ⟨t,browser,hb,event⟩

#tamarin_check_axioms refutation
end OAuth.exec307Attack
