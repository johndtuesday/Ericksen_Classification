import AppendixJ.PivotProfiles
namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section Jet
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ}
   (x y : Fin n → B)

theorem diff_add (p q : Poly n) : diff x y (p+q) = diff x y p + diff x y q := by
  simp [diff,add_mul,Finset.sum_add_distrib]

theorem diff_smul (c : ℂ) (p : Poly n) : diff x y (c • p) = c • diff x y p := by
  simp [diff,Finset.smul_sum,smul_mul_assoc]

theorem diff_pair (i j : Fin n) :
    diff x y (X i * X j) = x i*y j + x j*y i := by
  have h (k l : Fin n) : aeval (R := ℂ) x (pderiv k (X l)) = if l = k then 1 else 0 := by
    split_ifs with eq
    · subst l; simp
    · rw [pderiv_X_of_ne eq,map_zero]
  simp only [diff,Derivation.leibniz,smul_eq_mul,map_add,map_mul,aeval_X,h,add_mul,Finset.sum_add_distrib]
  simp [mul_ite,ite_mul]

/-- The first member of the sliced list uses just three curl rows. -/
theorem first_seed (s u : ℝ) (a : ℂ) :
    raw s u a 0 =
    translated a (let d := ascending s u
                  let R := forceAt d bx qx
                  let r := labelRatio d
                  R 6 + ((-2/(r+1) : ℂ) •
                    (((-(r+1)/(2*r) : ℂ) • R 2) + ((-1/2 : ℂ) • R 4)))) := by
  change translated a (lower (labelRatio (ascending s u))
    (forceAt (ascending s u) bx qx) tx 0) = _
  simp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,
    finProdFinEquiv,labelSymbol,restore,sub_eq_add_neg,add_comm]

end
end Ericksen.AppendixJ.Pivot
