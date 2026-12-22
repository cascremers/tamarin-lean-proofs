import TamarinTests.CertModels.Artificial

/- Small registry for the standalone driver test. Development corpus runs generate their own. -/
def Corpus.registry : List (String × Tamarin.Semantics.Theory) :=
  [("Artificial", CertModels.Artificial.deep)]
def Corpus.dataOnly : List (String × List Tamarin.Semantics.Lemma) := []
