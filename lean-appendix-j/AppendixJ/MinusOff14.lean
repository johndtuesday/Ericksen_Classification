import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open14Factors : Factors :=
  [([(262144,-1)], q56), ([(4160,-3)], q178)]

def open14Scalar : Terms := [(132,-4), (194,-4)]

theorem open14Check :
    verify false 5 3 open14Scalar open14Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
