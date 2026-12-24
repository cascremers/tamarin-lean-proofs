import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnChannel
import Shared.Commands.DaaQuoteProofCommands

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev identifier (payload : M) := atArg 0 payload

abbrev packet (a b c d bsn pseud payload challenge scalar nonceValue : M) :=
  pair (identifier payload) (pair bsn (pair a (pair b (pair c (pair d (pair (point bsn)
    (pair pseud (pair payload (pair challenge (pair scalar (pair nonceValue (lit "pcr_data"))))))))))))

run_cmd DaaQuoteProofCommands.reuse .signatures "abbrev Sent" "def Authentic"

def Authentic (ctx : Context) (r challenge : M) := ∀ n a b c d bsn pseud l e payload,
  challenge = hash n (commit a b c d bsn pseud l e) payload →
  Sent ctx (packet a b c d bsn pseud payload challenge (response r challenge (secret ctx)) n)

variable {ctx : Context} {p h k t payload n r challenge f digestValue a b c d bsn pseud l e : M}

theorem authentic (reply : Reply ctx p h t payload (response r challenge f) n)
    (req : Request ctx p h k t digestValue) (digestMatch : digestValue = commit a b c d bsn pseud l e)
    (sent : ∃ u, Act ctx.ex "Host_Sends_Quote" [p,h,k,packet a b c d bsn pseud payload
      (hash n digestValue payload) (response r challenge f) n] u)
    (target : f = secret ctx) : Authentic ctx r challenge := by
  subst f
  obtain ⟨k',c',req',hp,hh,hk,eq⟩ := reply r challenge rfl
  obtain ⟨rfl,rfl⟩ := agree req req'
  subst p h k digestValue challenge
  intro m x y z w base pseudo link proof msg hashed
  have hn := (List.cons.inj (Term.app.inj hashed).2).1
  have h1 := (List.cons.inj (List.cons.inj (Term.app.inj hashed).2).2).1
  have codes := List.cons.inj (Term.app.inj h1).2
  have items := (Term.app.inj codes.1).2
  have pay := (List.cons.inj (Term.app.inj (List.cons.inj codes.2).1).2).1
  simp only [List.cons.injEq] at items
  obtain ⟨_,rfl,rfl,rfl,rfl,points,rfl,rfl,rfl,_⟩ := items
  have sameBase : bsn = base := congrArg (fun m => atArg 0 (atArg 1 m)) points
  subst m msg base
  exact sent

run_cmd DaaQuoteProofCommands.reuse .signatures "theorem join" "end TPM" [("intro n a b c d e payload eq", "intro n a b c d bsn pseud l e payload eq")]

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteSecurity
