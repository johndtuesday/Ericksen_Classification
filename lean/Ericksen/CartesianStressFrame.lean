import Ericksen.CartesianCylinderTests
import Ericksen.CylinderPressureCovector

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Center and express a reference-body point in the fixed material length unit. -/
def rulerPoint (x : V) (r : ℝ) (D : Mat) (z : V) := x+r • Cartesian.linear D.transpose z

/-- Pull back a Cartesian stress to fixed orthonormal coordinates. -/
def rulerStress (T : V → Mat) (x : V) (r : ℝ) (D : Mat) (z : V) : Mat :=
  BlockStress.conjugate D (T (rulerPoint x r D z))

/-- The affine coordinate map multiplies the material ruler columns by the length unit. -/
theorem ruler_point_derivative (x : V) (r : ℝ) (D : Mat) (z : V) :
    HasFDerivAt (rulerPoint x r D) (r • Cartesian.linear D.transpose) z :=
  ((Cartesian.linear D.transpose).hasFDerivAt.const_smul r).const_add x

/-- The fixed material origin is the original mark. -/
theorem ruler_point_zero (x : V) (r : ℝ) (D : Mat) : rulerPoint x r D 0=x := by simp [rulerPoint]

/-- A row of a stress in the new coordinates is the rotated vector obtained by
contracting the original transposed stress against that fixed ruler direction. -/
theorem ruler_stress_row (T : V → Mat) (x : V) (r : ℝ) (D : Mat) (i : Fin 3) :
    (fun z => rulerStress T x r D z i)=fun z => (Cartesian.linear D)
      ((T (rulerPoint x r D z)).transpose.mulVec (D i)) := by
  funext z j
  simp only [rulerStress,BlockStress.conjugate,mul_apply,transpose_apply,Cartesian.linear_apply,
    mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro h _
  ring

/-- Vector divergence under a fixed orthonormal coordinate change, including the scale factor. -/
theorem ruler_vector_div (Vf : V → V) (x : V) (r : ℝ) (D : Mat) (ort : D.transpose*D=1)
    (z : V) (df : DifferentiableAt ℝ Vf (rulerPoint x r D z)) :
    vectorDiv (fun q => Cartesian.linear D (Vf (rulerPoint x r D q))) z =
      r*vectorDiv Vf (rulerPoint x r D z) := by
  let y := rulerPoint x r D z
  let U := fun q => Cartesian.linear D (Vf (rulerPoint x r D q))
  have h := (Cartesian.linear D).hasFDerivAt.comp z (df.hasFDerivAt.comp z (ruler_point_derivative x r D z))
  have coord (j : Fin 3) : Cartesian.linear D.transpose (basisVector j)=D j := by
    ext k; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]
  have jacU : jac U z = r • (D*jac Vf y*D.transpose) := by
    ext i j
    change fderiv ℝ U z (basisVector j) i=_
    rw [show fderiv ℝ U z=_ from h.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,coord,map_smul,
      Pi.smul_apply,smul_eq_mul,Cartesian.linear_apply]
    rw [←mat_action Vf (rulerPoint x r D z),mulVec_mulVec]
    change r*((D*jac Vf y).mulVec (D j)) i=_
    rfl
  change (chartJac U z).trace=r*(chartJac Vf y).trace
  rw [chartJac_eq (show DifferentiableAt ℝ U z from h.differentiableAt),chartJac_eq df,jacU,trace_smul,trace_mul_cycle,ort,one_mul]
  rfl

/-- Divergence of the contracted transpose of a stress. This identity does not
use symmetry or the pressure equation. -/
theorem contracted_row_div (T : V → Mat) (v y : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun q => T q i j) y) :
    vectorDiv (fun q => (T q).transpose.mulVec v) y=dot (divergence T y) v := by
  change (∑ i, fderiv ℝ (fun q => ∑ j,T q j i*v j) y (basisVector i))=_
  simp only [fderiv_sum (fun j _ => (reg j _).mul_const _),ContinuousLinearMap.sum_apply,
    fderiv_mul_const (reg _ _),ContinuousLinearMap.smul_apply,smul_eq_mul,dot,divergence,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Stress divergence transforms as a vector multiplied by the coordinate length unit. -/
theorem ruler_stress_div (T : V → Mat) (x : V) (r : ℝ) (D : Mat) (ort : D.transpose*D=1)
    (z : V) (reg : ∀ i j,DifferentiableAt ℝ (fun q => T q i j) (rulerPoint x r D z)) (i : Fin 3) :
    divergence (rulerStress T x r D) z i=r*dot (divergence T (rulerPoint x r D z)) (D i) := by
  let B := fun q => (T q).transpose.mulVec (D i)
  have db : DifferentiableAt ℝ B (rulerPoint x r D z) := by
    apply differentiableAt_pi.mpr; intro j
    change DifferentiableAt ℝ (fun q => ∑ k,T q k j*D i k) _
    exact DifferentiableAt.sum fun k _ => (reg k j).mul_const _
  change vectorDiv (fun q => rulerStress T x r D q i) z=_
  rw [ruler_stress_row,ruler_vector_div _ _ _ _ ort _ db,contracted_row_div _ _ _ reg]

/-- Congruence of stresses on a neighborhood implies equality of their Cartesian forces there. -/
theorem stress_div_germ {T U : V → Mat} {o : V} (eq : T =ᶠ[𝓝 o] U) :
    divergence T =ᶠ[𝓝 o] divergence U := by
  filter_upwards [eq.eventuallyEq_nhds] with y h
  funext i
  apply Finset.sum_congr rfl; intro j _
  exact DFunLike.congr_fun ((h.fun_comp (fun M : Mat => M i j)).fderiv_eq (𝕜:=ℝ)) _

/-- The measured relative strain is the pullback of the original material Gram
tensor throughout a neighborhood, in the very same fixed ruler used for the jets. -/
theorem placement_stress_germ {d : V} (f : BasedFrame d) {r : ℝ} (hr : r≠0) (D : Mat) :
    placementStrain (cartesianPlacement f r D) =ᶠ[𝓝 (0:V)]
      rulerStress (pullMetric (placed f.chart)) f.chart.base.coords r D := by
  let X := rulerPoint f.chart.base.coords r D
  have near := (ruler_point_derivative f.chart.base.coords r D 0).continuousAt.tendsto
  rw [ruler_point_zero] at near
  filter_upwards [near.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with z hz
  have df : DifferentiableAt ℝ (placed f.chart) (rulerPoint f.chart.base.coords r D z) :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hz)).differentiableAt (by simp)
  funext i j
  change dotProduct _ _=_
  rw [normalized_placement_column f D hr z df,normalized_placement_column f D hr z df]
  change dotProduct (fderiv ℝ (placed f.chart) (X z) (D i)) (fderiv ℝ (placed f.chart) (X z) (D j))=_
  rw [←mat_action,←mat_action]
  simp only [rulerStress,BlockStress.conjugate,pullMetric,chartJac_eq df,mul_apply,transpose_apply,
    mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  simp only [Fin.sum_univ_three,X]; ring

end
end Ericksen.Plane.CylinderModes
