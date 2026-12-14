import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression4Factors : Factors :=
  [([(3,-4), (1,-4)], q41), ([(3,1), (1,1)], q181), ([(2,-1), (0,-1)], q182), ([(1,4)], q213)]

def progression4Scalar : Terms := [(7,-64), (5,-64)]

theorem progression4Check :
    verify true 1 2 progression4Scalar progression4Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
