import Ericksen.ScrewPitchVariation
import Ericksen.CylinderGramGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix Meridian

/-- Cartesian form of the rotating axial shear with components R/r and T/r.
The two numerators retain the derivatives of the moving cylindrical frame. -/
def cartesianAxialCross (R T : ℝ) (x : V) : Mat :=
  axialCross ((R*x 0-T*x 1)/radiusSq x) ((R*x 1+T*x 0)/radiusSq x)

/-- At every positive radius the cross tensor is exactly the rotated
cylindrical increment, for arbitrary azimuth and axial label. -/
theorem axial_cross_in_polar (R T θ z : ℝ) {r : ℝ} (pr : 0<r) :
    cartesianAxialCross R T (cyl r θ z)=
      BlockStress.conjugate (F3.rotation θ) ((1/r) • axialCross R T) := by
  rw [cartesianAxialCross,BlockStress.radius_cyl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialCross,BlockStress.conjugate,F3.rotation,mul_apply,Fin.sum_univ_three,cyl,smul_eq_mul] <;>
    field_simp [pr.ne'] <;> ring

/-- The full Cartesian divergence of both pitch-induced axial shears
vanishes everywhere away from the axis. -/
theorem cartesian_axial_cross_divergence (R T : ℝ) {x : V} (hr : radiusSq x≠0) :
    divergence (cartesianAxialCross R T) x=0 := by
  let P := fun i : Fin 3 => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have u := (((P 0).hasFDerivAt (x:=x)).mul (P 0).hasFDerivAt).add
    (((P 1).hasFDerivAt (x:=x)).mul (P 1).hasFDerivAt)
  change HasFDerivAt radiusSq _ x at u
  have du := (hasDerivAt_inv hr).comp_hasFDerivAt x u
  have d₀ := ((((P 0).hasFDerivAt (x:=x)).const_mul R).sub ((P 1).hasFDerivAt.const_mul T)).mul du
  have d₁ := ((((P 1).hasFDerivAt (x:=x)).const_mul R).add ((P 0).hasFDerivAt.const_mul T)).mul du
  simp only [←div_eq_mul_inv] at d₀
  simp only [←div_eq_mul_inv] at d₁
  change HasFDerivAt (fun y : V=>(R*y 0-T*y 1)*(radiusSq y)⁻¹) _ x at d₀
  change HasFDerivAt (fun y : V=>(R*y 1+T*y 0)*(radiusSq y)⁻¹) _ x at d₁
  ext i; fin_cases i <;>
    simp [divergence,cartesianAxialCross,axialCross,Fin.sum_univ_three,div_eq_mul_inv,d₀.fderiv,d₁.fderiv,P,basisVector,smul_eq_mul] <;>
    field_simp [hr] <;> simp only [radiusSq] <;> ring

/-- Complete finite-pitch stress correction in Cartesian coordinates.
H/r² is the hoop increment and Z/r² the axial normal increment. -/
def pitchStressCorrection (R T H Z : ℝ) (x : V) : Mat :=
  cartesianAxialCross R T x +
    cylindricalStress (fun u=>H/u) (fun u=> -H/u^2) (fun _=>0) (fun u=>Z/u) x

/-- The Cartesian divergence of the full correction is purely radial,
quadratic in physical pitch for the forward strain and zero for its adjugate. -/
theorem pitch_stress_correction_divergence (R T H Z : ℝ) {x : V} (hr : radiusSq x≠0) :
    divergence (pitchStressCorrection R T H Z) x =
      (-H/(radiusSq x)^2) • ![x 0,x 1,0] := by
  let u := radiusSq x
  have h₀ := (hasDerivAt_const u H).div (hasDerivAt_id' u) hr
  have h₁ := (hasDerivAt_const u (-H)).div ((hasDerivAt_id' u).pow 2) (pow_ne_zero _ hr)
  have h₂ := (hasDerivAt_const u Z).div (hasDerivAt_id' u) hr
  let N := cylindricalStress (fun v=>H/v) (fun v=> -H/v^2) (fun _=>0) (fun v=>Z/v)
  have nr (i j : Fin 3) : DifferentiableAt ℝ (fun y=>N y i j) x :=
    differentiableAt_pi.mp (cylindricalStress_rows _ _ _ _ x h₀.differentiableAt h₁.differentiableAt
      (differentiableAt_const _) h₂.differentiableAt i) j
  have rad : DifferentiableAt ℝ radiusSq x := by unfold radiusSq; fun_prop
  have inv : DifferentiableAt ℝ (fun y=>(radiusSq y)⁻¹) x := (hasDerivAt_inv hr).differentiableAt.comp x rad
  have cr (i j : Fin 3) : DifferentiableAt ℝ (fun y=>cartesianAxialCross R T y i j) x := by
    fin_cases i <;> fin_cases j <;> simp only [cartesianAxialCross,axialCross,cons_val_zero,cons_val_one,cons_val_two,cons_val_fin_one,div_eq_mul_inv] <;> first | exact differentiableAt_const _ | exact DifferentiableAt.mul (by fun_prop) inv
  have add : divergence (pitchStressCorrection R T H Z) x =
      divergence (cartesianAxialCross R T) x+divergence N x := by
    ext i; unfold divergence; rw [Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change fderiv ℝ (fun y=>cartesianAxialCross R T y i j+N y i j) x _=_
    rw [fderiv_add (cr i j) (nr i j),ContinuousLinearMap.add_apply]
  rw [add,cartesian_axial_cross_divergence _ _ hr,zero_add]
  dsimp only [N]
  rw [cylindricalStress_divergence _ _ _ _ x h₀.differentiableAt h₁.differentiableAt
    (differentiableAt_const _) h₂.differentiableAt,h₀.deriv,h₁.deriv]
  congr 1
  dsimp only [u]
  field_simp [hr]; ring

/-- The force correction is conservative with explicit pressure H/(2r²).
This statement uses the Cartesian derivative of the pressure potential. -/
theorem pitch_stress_correction_pressure (R T H Z : ℝ) {x : V} (hr : radiusSq x≠0) (i : Fin 3) :
    divergence (pitchStressCorrection R T H Z) x i =
      fderiv ℝ (fun y=>H/(2*radiusSq y)) x (basisVector i) := by
  let P := fun j : Fin 3 => (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)
  have u := (((P 0).hasFDerivAt (x:=x)).mul (P 0).hasFDerivAt).add
    (((P 1).hasFDerivAt (x:=x)).mul (P 1).hasFDerivAt)
  change HasFDerivAt radiusSq _ x at u
  have pot := ((hasDerivAt_const (radiusSq x) H).div ((hasDerivAt_id' (radiusSq x)).const_mul 2) (mul_ne_zero two_ne_zero hr)).comp_hasFDerivAt x u
  change HasFDerivAt (fun y=>H/(2*radiusSq y)) _ x at pot
  rw [pitch_stress_correction_divergence _ _ _ _ hr,pot.fderiv]
  fin_cases i <;> simp [P,basisVector,smul_eq_mul] <;> field_simp [hr] <;> ring

end
end Ericksen.Plane.CylinderModes
