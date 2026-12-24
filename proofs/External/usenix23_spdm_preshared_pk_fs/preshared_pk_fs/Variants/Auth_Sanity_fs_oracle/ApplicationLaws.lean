import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.ApplicationLaws
import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.Theory

namespace spdm_pk_fs.Exchange
open Tamarin.Semantics GroundExecution spdm_pk_auth.Exchange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem extendFs (tail : Steps)
    (base : sourceTheory.IsAdmissibleTrace (actionsTrace (witness ++ tail)))
    (conv : observations (witness ++ tail) "OneSession" List.head? =
      [(69,some (cls (.pub "Resp".toUTF8))),(71,some (cls (.pub "Init".toUTF8)))])
    (init : (positions (witness ++ tail) "OnlyOnceInit").length ≤ 1)
    (resp : (positions (witness ++ tail) "OnlyOnceResp").length ≤ 1)
    (request : (positions (witness ++ tail) "OneSessionEnd").length ≤ 1)
    (reply : (positions (witness ++ tail) "OneSessionEndReply").length ≤ 1)
    (messages : Models sourceTheory.sig (actionsTrace (witness ++ tail)) SingleMessage.deep) : spdm_pk_fs.deep.IsAdmissibleTrace (actionsTrace (T := sourceTheory) (witness ++ tail)) := by
  refine ⟨base.1, ?_⟩
  intro r hr
  change r ∈ [OneSharedPK.deep,OneCertificate.deep,SingleRootCert.deep,resetGetVersionInit.deep,
    updateKey.deep,rep_endSession.deep,init_endSession.deep,equality.deep,singleConversation.deep,
    singleKeyUpdateInit.deep,singleKeyUpdateResp.deep,SingleEndSessionRequest.deep,
    SingleEndSessionReply.deep,SingleMessage.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 0) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 1) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 2) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 3) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 4) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 5) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 6) (by decide))
  · exact base.2 _ (List.getElem_mem (l := sourceTheory.restrictions) (n := 7) (by decide))
  · intro θ _ role _ t u ⟨a,b⟩
    exact twoRows a b 69 71 (.pub "Resp".toUTF8) (.pub "Init".toUTF8) conv
      (spdm_pk_auth.distinctFreeMessages _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · intro θ _ tid _ sid _ t u ⟨a,b⟩
    exact once a b init
  · intro θ _ tid _ sid _ t u ⟨a,b⟩
    exact once a b resp
  · intro θ _ t u ⟨a,b⟩
    exact once a b request
  · intro θ _ t u ⟨a,b⟩
    exact once a b reply
  · exact messages

end spdm_pk_fs.Exchange
