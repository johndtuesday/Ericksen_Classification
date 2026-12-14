import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open4Factors : Factors :=
  [([(69,-8), (129,-8)], q32),
   ([(71,-30), (7,26), (69,-30), (5,26), (131,-30), (67,26), (129,-30), (65,26)], q41),
   ([(132,-20), (68,16), (130,-20), (66,16)], q79), ([(7,1), (5,1), (67,1), (65,1)], q181),
   ([(70,-5), (6,4), (68,-5), (4,4), (130,-5), (66,4), (128,-5), (64,4)], q182)]

def open4Scalar : Terms := [(75,-64), (73,-64), (135,-64), (133,-64)]

theorem open4Check :
    verify false 1 2 open4Scalar open4Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
