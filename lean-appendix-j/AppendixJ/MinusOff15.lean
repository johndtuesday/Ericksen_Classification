import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open15Factors : Factors :=
  [([(0,1)], q56)]

def open15Scalar : Terms := [(132,-24), (194,-24)]

theorem open15Check :
    verify false 6 2 open15Scalar open15Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
