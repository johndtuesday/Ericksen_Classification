import AppendixJ.FlashReconstruct

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Axial (Y)
theorem read02 (a : ℂ) (y : Y) (i : Fin 17) :
    Represents a (freeVars y) (curve02 i) (shift a (line a (block0 y + block2 y)) i) := by
  intro d _
  match d with
  | 0 => simp [curve02,shift,line,arc,Polar.arc,center_read]
  | 1 =>
    simp [curve02,shift,line,arc,Polar.arc]
    fin_cases i <;> norm_num [slice02,linear,Bag.read,Bag.empty,val,free_monomial,Axial.monomial,
      Minus.Sparse.mon,freeVars,Fin.ofNat',block0,block2] <;> first | rfl | exact Or.inl rfl
  | d+2 => simp [curve02,shift,line,arc,Polar.arc,Bag.empty,Bag.read,val,Polynomial.coeff_C]

theorem target02 (a : ℂ) (y : Y) :
    Axial.read a (Axial.monomial y) face02 = expected a (block0 y + block2 y) := by
  norm_num [expected,face02,Axial.source298,Axial.read,Axial.monomial,Minus.Sparse.mon,
    Fin.ofNat',block0,block2]
  exact Or.inl rfl

end
end Ericksen.AppendixJ.Collision
