import TamarinCert.Driver
import Corpus

def main : List String → IO UInt32 :=
  Tamarin.Cert.Driver.run Corpus.registry Corpus.dataOnly
