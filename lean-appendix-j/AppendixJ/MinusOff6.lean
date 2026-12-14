import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open6Factors : Factors :=
  [([(0,-1)], q32), ([(1,-1)], q37)]

def open6Scalar : Terms := [(66,-8), (64,-8)]

theorem open6Check :
    verify false 2 2 open6Scalar open6Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
