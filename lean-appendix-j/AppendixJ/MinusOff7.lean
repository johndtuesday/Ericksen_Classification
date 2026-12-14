import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open7Factors : Factors :=
  [([(0,-1)], q41)]

def open7Scalar : Terms := [(66,-4), (2,4)]

theorem open7Check :
    verify false 3 2 open7Scalar open7Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
