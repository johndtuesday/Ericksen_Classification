import Ericksen.RealStateJetRows
import Ericksen.ResidualCircuitValues

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Compatibility

/-- Antisymmetry of the coefficient in the signed nine-entry bracket table. -/
theorem reading_coeff_skew (b : Vec 9) (i j l : Fin 3) : Frame.coeff b i j l= -Frame.coeff b j i l := by
  fin_cases i <;> fin_cases j <;> simp [Frame.coeff]

/-- The two Koszul coefficient identities are exact on arbitrary bracket data.
Only the diagonal weights being nonzero is needed here. -/
theorem reading_koszul_identities (w : V) (unit : ∀ i,w i≠0) (b : Vec 9) (i j k : Fin 3) :
    gamma w b i j k-gamma w b j i k=Frame.coeff b i j k ∧
    w k*gamma w b i j k= -(w j*gamma w b i k j) := by
  simp only [gamma,smul_eq_mul]
  rw [reading_coeff_skew b j i k,reading_coeff_skew b k j i,reading_coeff_skew b i k j]
  constructor <;> field_simp [unit] <;> ring

/-- Jacobi discrepancy for one ordered triple at a formal first jet. -/
def readingJacobi (b : Vec 9) (v : Vec 27) (i j k l : Fin 3) :=
  let x:=fun a m=>v (idx a m)
  Frame.coeff (x i) j k l+Frame.coeff (x j) k i l+Frame.coeff (x k) i j l+
    ∑ m, (Frame.coeff b j k m*Frame.coeff b i m l+Frame.coeff b k i m*Frame.coeff b j m l+
      Frame.coeff b i j m*Frame.coeff b k m l)

/-- Algebraic curvature is alternating in the two differentiation slots. -/
theorem reading_curvature_first (w : V) (b : Vec 9) (v : Vec 27) (i j k l : Fin 3) :
    curvature w b v i j k l= -curvature w b v j i k l := by
  simp only [curvature,neg_add_rev,←Finset.sum_neg_distrib]
  have eq : ∀ m,-(gamma w b i k m*gamma w b j m l-gamma w b j k m*gamma w b i m l-
      Frame.coeff b j i m*gamma w b m k l)=gamma w b j k m*gamma w b i m l-
      gamma w b i k m*gamma w b j m l-Frame.coeff b i j m*gamma w b m k l := by
    intro m;rw [reading_coeff_skew b j i m];ring
  simp only [eq];ring

/-- Lowering the last index makes the remaining curvature slots alternating,
without any Jacobi or compatibility requirement on the supplied jet. -/
theorem reading_curvature_last (w : V) (unit : ∀ i,w i≠0) (b : Vec 9) (v : Vec 27) (i j k l : Fin 3) :
    w l*curvature w b v i j k l= -(w k*curvature w b v i j l k) := by
  let g:=gamma w b
  have skew (a j k) : w k*g a j k= -(w j*g a k j):=(reading_koszul_identities w unit b a j k).2
  have skewv (a j k l : Fin 3) := (reading_koszul_identities w unit (fun m=>v (idx a m)) j k l).2
  have pro (i j k l m) : w l*(g j k m*g i m l)=w k*(g i l m*g j m k) := by
    linear_combination g j k m*skew i m l - g i l m*skew j k m
  have term (m) : w l*(g j k m*g i m l-g i k m*g j m l-Frame.coeff b i j m*g m k l)=
      -(w k*(g j l m*g i m k-g i l m*g j m k-Frame.coeff b i j m*g m l k)) := by
    linear_combination pro i j k l m - pro j i k l m - Frame.coeff b i j m*skew m k l
  unfold curvature
  have sums:=congrArg (fun f : Fin 3 → ℝ=>∑ m,f m) (funext term)
  simp only [Finset.sum_neg_distrib,←Finset.mul_sum,g] at sums
  linear_combination sums + skewv i j k l - skewv j i k l

/-- The cyclic curvature sum equals precisely the Jacobi discrepancy at the
given jet. In particular this is valid for an unintegrated formal frame. -/
theorem reading_curvature_cyclic (w : V) (unit : ∀ i,w i≠0) (b : Vec 9) (v : Vec 27) (i j k l : Fin 3) :
    curvature w b v i j k l+curvature w b v j k i l+curvature w b v k i j l=readingJacobi b v i j k l := by
  let g:=gamma w b
  let B:=Frame.coeff b
  have tors (a j k) : g a j k-g j a k=B a j k:=(reading_koszul_identities w unit b a j k).1
  have tv (a i j k : Fin 3):=(reading_koszul_identities w unit (fun m=>v (idx a m)) i j k).1
  let T:=fun i j k m=>g j k m*g i m l-g i k m*g j m l-B i j m*g m k l
  have each (m) : T i j k m+T j k i m+T k i j m=B j k m*B i m l+B k i m*B j m l+B i j m*B k m l := by
    dsimp only [T]
    linear_combination g i m l*tors j k m+g j m l*tors k i m+g k m l*tors i j m+
      B j k m*tors i m l+B k i m*tors j m l+B i j m*tors k m l
  have sum:=congrArg (fun f : Fin 3 → ℝ=>∑ m,f m) (funext each)
  simp only [Finset.sum_add_distrib] at sum
  unfold curvature readingJacobi
  simp only [Finset.sum_add_distrib]
  dsimp only [T,g,B] at sum
  linear_combination sum+tv i j k l+tv j k i l+tv k i j l

end
end Ericksen.Plane.Dilation
