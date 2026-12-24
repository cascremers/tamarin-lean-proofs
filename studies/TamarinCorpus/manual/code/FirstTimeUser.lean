-- The theory of `manual/code/FirstTimeUser.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `FirstTimeUser.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory FirstTimeUser
begin


/* Alice&Bob specification

	I knows:k
	R knows:k
	I -> R: senc(n,k) 

*/

builtins: symmetric-encryption

/* protocol */

rule setup:
	[ Fr(~k), Fr(~m) ]
	--[]->
	[ AgSt($I,<~k,~m>), AgSt($R,~k) ]

rule I_1: 
	[ AgSt($I,<~k,~m>) ]
 	--[ Send($I,~m) ]-> 
	[ Out(senc(~m,~k)) ]

rule R_1:
	[ AgSt($R,~k), In(senc(m,~k))  ]
	--[ Receive($R,m), Secret(m) ]->
	[ ]

lemma nonce_secret: 
	"All m #i #j. Secret(m) @i & K(m) @j ==> F"

lemma functional: exists-trace
	"Ex I R m #i #j.
		Send(I,m) @i
		& Receive(R,m) @j "

end
#end_spthy

#tamarin_dylean FirstTimeUser.deep as FirstTimeUser.Replay
