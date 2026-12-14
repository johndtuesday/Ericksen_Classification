import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression15Factors : Factors :=
  [([(0,1)], q56)]

def progression15Scalar : Terms := [(4,-24), (2,-24)]

theorem progression15Check :
    verify true 6 2 progression15Scalar progression15Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
