import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression11Factors : Factors :=
  [([(0,-1)], q181)]

def progression11Scalar : Terms := [(2,-8)]

theorem progression11Check :
    verify true 4 2 progression11Scalar progression11Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
