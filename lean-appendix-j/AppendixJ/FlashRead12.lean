import AppendixJ.FlashReconstruct

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Axial (Y)
theorem read12 (a : ℂ) (y : Y) (i : Fin 17) :
    Represents a (freeVars y) (curve12 i) (shift a (line a (block1 y + block2 y)) i) := by
  intro d _
  match d with
  | 0 => simp [curve12,shift,line,arc,Polar.arc,center_read]
  | 1 =>
    simp [curve12,shift,line,arc,Polar.arc]
    fin_cases i <;> norm_num [slice12,linear,Bag.read,Bag.empty,val,free_monomial,Axial.monomial,
      Minus.Sparse.mon,freeVars,Fin.ofNat',block1,block2] <;> first | rfl | exact Or.inl rfl
  | d+2 => simp [curve12,shift,line,arc,Polar.arc,Bag.empty,Bag.read,val,Polynomial.coeff_C]

theorem target12 (a : ℂ) (y : Y) :
    Axial.read a (Axial.monomial y) Axial.source298.quadratic = expected a (block1 y + block2 y) := by
  norm_num [expected,Axial.source298,Axial.read,Axial.monomial,Minus.Sparse.mon,
    Fin.ofNat',block1,block2]
  rfl

end
end Ericksen.AppendixJ.Collision
