import AppendixJ.ThirdRay

namespace Ericksen.AppendixJ.Third
noncomputable section
open Polynomial
set_option maxHeartbeats 6600000
set_option maxRecDepth 14000

theorem ray_jet0 (d : Fin 3 → ℂ) (a b : ℂ) (i j) :
    rayD 0 a b i (rayB 0 a b j) =
      labelJet d (rayB 0 a b) (readSix (rayD 0 a b) (rayB 0 a b)) i j := by
  rw [ray_first]
  fin_cases i <;> fin_cases j <;>
    simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,ray_six,rayB,rateSix,
      selectSix,cylinderBrackets,cylinderRates,smul_eq_C_mul,map_ofNat C] <;> ring

end
end Ericksen.AppendixJ.Third
