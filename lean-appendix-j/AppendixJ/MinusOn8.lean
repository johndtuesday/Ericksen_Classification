import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression8Factors : Factors :=
  [([(0,1)], q213)]

def progression8Scalar : Terms := [(2,-16), (0,-16)]

theorem progression8Check :
    verify true 2 2 progression8Scalar progression8Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
