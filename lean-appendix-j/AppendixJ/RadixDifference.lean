import AppendixJ.RadixEngine
import AppendixJ.RadixMasks
import AppendixJ.RadixTable
import AppendixJ.RadixCurveTable
import AppendixJ.RadixReverse
import AppendixJ.HeisenbergMinors

namespace Ericksen.AppendixJ.Radix
open Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Difference after clearing the row denominator, separating
characters, and multiplying through by the common power of D. -/
def difference (r : Fin 56) (k : Fin 17) (a b : Fin 4) (z p : Form) : Four :=
  minus (times z (twist b (raw k r)))
    (times (.pow c1 (multiplicity r)) (twist a (inject p)))

def ordinaryCheck (i j : Fin 14) :=
  vanishes quiet (difference (heisenbergOrdinaryRows i)
    (heisenbergOrdinaryColumns (.inl j)) (rowOff i) (colOff j) (scaleOff i) (entry i j))

def specialCheck (i j : Fin 14) :=
  vanishes quietRev (difference (heisenbergProgressionRows i)
    (heisenbergProgressionColumns (.inl j)) (rowOn i) (colOn j) (scaleOn i) (curveEntry i j))

end
end Ericksen.AppendixJ.Radix
