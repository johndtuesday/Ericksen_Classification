import Ericksen.RotationFluxBounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Matrix Ericksen.Local
open scoped ENNReal
noncomputable section

/-- The ordinary Cartesian determinant in product coordinates. -/
theorem plane_linear_determinant (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    D.det=(D (1,0)).1*(D (0,1)).2-(D (0,1)).1*(D (1,0)).2 := by
  change D.toLinearMap.det=_
  rw [←LinearMap.det_toMatrix (Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The Cartesian Jacobian of a local metric pullback converts the rotation
area density into the source Gram density exactly. -/
theorem rotation_density_pullback (P : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (s : V) {b : ℝ}
    (spin : b≠0) (pr : 0<(P p).1) (sum : ∑ i,s i=1)
    (met : ∀ h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram s h k) :
    |(fderiv ℝ P p).det| *(1/(b^2*(P p).1^2))=Real.sqrt (s 0*s 1*s 2) := by
  let u:=fderiv ℝ P p (1,0);let v:=fderiv ℝ P p (0,1)
  let B:=b^2*(P p).1^2
  have pb : 0<B:=mul_pos (sq_pos_of_ne_zero spin) (sq_pos_of_pos pr)
  have m (h k : ℝ × ℝ):=(div_eq_iff pb.ne').mp (met h k)
  have det : (u.1*v.2-v.1*u.2)^2=(s 0*s 1*s 2)*B^2:=by
    rw [←killing_section_determinant s sum]
    calc
      _=(u.1*u.1+u.2*u.2)*(v.1*v.1+v.2*v.2)-(u.1*v.1+u.2*v.2)^2:=by ring
      _=_:=by dsimp only [u,v];rw [m,m,m];ring
  change |(fderiv ℝ P p).det| *(1/B)=_
  rw [plane_linear_determinant]
  change |u.1*v.2-v.1*u.2| *(1/B)=_
  have sq : (|u.1*v.2-v.1*u.2| *(1/B))^2=s 0*s 1*s 2:=by rw [mul_pow,sq_abs,det];field_simp
  rw [←sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg (u.1*v.2-v.1*u.2)) (one_div_nonneg.mpr pb.le))]

/-- Exact change of measured area for every Borel patch on which the actual
radius-height map is injective. No uniform derivative estimate is required. -/
theorem rotation_area_image (P : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ → V) {b : ℝ} (spin : b≠0)
    {E : Set (ℝ × ℝ)} (me : MeasurableSet E) (inj : InjOn P E)
    (dif : ∀ p∈E,DifferentiableAt ℝ P p) (pos : ∀ p∈E,0<(P p).1) (sum : ∀ p∈E,∑ i,s p i=1)
    (met : ∀ p∈E,∀ h k,let u:=fderiv ℝ P p h;let v:=fderiv ℝ P p k
      (u.1*v.1+u.2*v.2)/(b^2*(P p).1^2)=killingSectionGram (s p) h k) :
    rotationPlaneArea b (P '' E)=killingPlaneArea s E := by
  have jet:=fun p hp=>(dif p hp).hasFDerivAt.hasFDerivWithinAt (s:=E)
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod];infer_instance
  rw [rotationPlaneArea,withDensity_apply _ (measurable_image_of_fderivWithin me jet inj),
    killingPlaneArea,withDensity_apply _ me,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me jet inj]
  apply setLIntegral_congr_fun me
  filter_upwards [] with p
  intro hp
  rw [if_pos (pos p hp),←ENNReal.ofReal_mul (abs_nonneg _),rotation_density_pullback P p (s p) spin (pos p hp) (sum p hp) (met p hp)]
end
end Ericksen.OneTwist
