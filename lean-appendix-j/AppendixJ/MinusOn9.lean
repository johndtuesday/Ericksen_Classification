import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def progression9Factors : Factors :=
  [([(5,-640), (3,-1088), (1,-640)], q5), ([(5,-54), (3,-204), (1,-54)], q26),
   ([(6,4800), (4,17280), (2,4800)], q37), ([(7,2371), (5,12249), (3,12249), (1,2371)], q41),
   ([(5,-862), (3,-860), (1,-862)], q43), ([(5,848), (3,928), (1,848)], q47),
   ([(7,212), (5,444), (3,444), (1,212)], q49), ([(6,-960), (4,-3456), (2,-960)], q105),
   ([(5,-53), (3,-58), (1,-53)], q156), ([(6,53), (4,58), (2,53)], q171), ([(1,96)], q178),
   ([(1,-96)], q179), ([(7,44), (5,36), (3,36), (1,44)], q181),
   ([(6,441), (4,2043), (2,2043), (0,441)], q182), ([(5,70), (3,44), (1,70)], q187)]

def progression9Scalar : Terms := [(7,-9216), (5,-18432), (3,-9216)]

theorem progression9Check :
    verify true 0 2 progression9Scalar progression9Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
