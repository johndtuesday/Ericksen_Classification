import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression14Factors : Factors :=
  [([(6,1), (4,-11), (2,-5), (0,7)], q3), ([(2,-2), (0,-2)], q56), ([(0,12)], q178)]

def progression14Scalar : Terms := [(6,-8), (4,80), (2,88)]

theorem progression14Check :
    verify true 5 2 progression14Scalar progression14Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
