import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

/-!
  Facts and actions with more than 32 arguments. Lean writes a list literal of 33 or more
  elements as `%[…]`, which is not a pattern, so `Fact.decode?` and `Action.decode?` match on
  `x1 :: … :: []` for them (`listPattern` in `DSL.lean`). TLS 1.3 with extended key update has a
  fact with 33 arguments.
-/

theory LongArgs
begin

rule Init:
  [ In(x) ]
  -[ A(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x) ]->
  [ St(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x) ]

rule Use:
  [ St(y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33) ]
  -[ B(y1, y33) ]->
  [ Out(⟨y1, y33⟩) ]

lemma reach:
  exists-trace
  Ex x #i #j. A(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x) @ #i & B(x, x) @ #j

end
