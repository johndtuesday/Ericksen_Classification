import AppendixJ.MinusTable
import AppendixJ.MinusWitness

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

def open2Factors : Factors :=
  [([(33554504,-1), (33554566,-23), (33554502,15), (33554628,-22), (33554564,-8), (33554500,16),
      (33554626,-23), (33554562,15), (33554624,-1)], q3),
   ([(17039430,-2), (17039492,-16), (17039428,10), (17039554,-14), (17039490,8), (17039552,-2)], q3),
   ([(16781382,-18), (16781444,-48), (16781380,-6), (16781506,-30), (16781442,-24), (16781504,-18)], q3),
   ([(266308,-24), (266370,-48), (266432,-24)], q3), ([(8260,-24), (8322,-48), (8384,-24)], q3),
   ([(33554436,2), (33554498,2), (33554434,2), (33554496,2)], q56),
   ([(33554562,6), (33554498,-6)], q178), ([(16781378,12), (16781440,12)], q178)]

def open2Scalar : Terms := [(264,-12), (200,24), (136,-12), (262,-12), (198,24), (134,-12)]

theorem open2Check :
    verify false 4 4 open2Scalar open2Factors = true := by
  decide +kernel

end Ericksen.AppendixJ.Minus
