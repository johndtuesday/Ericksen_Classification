import Ericksen.LogCylinderTrace
import Ericksen.RadialStress
import Ericksen.F3Equilibrium
import Ericksen.Compressible

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff
noncomputable section

private abbrev proj (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

/-- Change of orthonormal frame from radial, angular, axial to Cartesian. -/
def cylinderAxes (y : V) : Mat :=
  let r := Real.sqrt (radiusSq y)
  !![y 0/r,-(y 1/r),0; y 1/r,y 0/r,0; 0,0,1]

theorem cylinder_axes_at_polar {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylinderAxes (cyl r θ z) = F3.rotation θ := by
  simp only [cylinderAxes,BlockStress.radius_cyl,Real.sqrt_sq hr.le]
  simp [cyl,F3.rotation,hr.ne']

/-- A tensor with constant orthonormal cylindrical components, expressed
on the punctured Cartesian development. -/
def rotatedCylinderTensor (K : Mat) (y : V) : Mat := cylinderAxes y * K * (cylinderAxes y).transpose

private def radialDistance (y : V) := Real.sqrt (radiusSq y)

private theorem distance_derivative {y : V} (hy : 0 < radiusSq y) :
    HasFDerivAt radialDistance ((1/(2*radialDistance y)) •
      ((y 0 • proj 0 + y 0 • proj 0) + (y 1 • proj 1 + y 1 • proj 1))) y := by
  have x := (proj 0).hasFDerivAt (x := y)
  have u := (proj 1).hasFDerivAt (x := y)
  exact (Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y ((x.mul x).add (u.mul u))

/-- Direct Cartesian differentiation gives the axial component of div K
for any constant cylindrical matrix. Only its axial–radial entry survives. -/
theorem rotated_tensor_axial_divergence (K : Mat) {y : V} (hy : 0 < radiusSq y) :
    divergence (rotatedCylinderTensor K) y 2 = K 2 0 / Real.sqrt (radiusSq y) := by
  let ρ := radialDistance y
  have hp : 0 < ρ := Real.sqrt_pos.mpr hy
  have hs : ρ^2 = (y 0)^2+(y 1)^2 := by
    simpa [ρ,radialDistance,radiusSq,pow_two] using Real.sq_sqrt hy.le
  have e0 : (fun p : V => rotatedCylinderTensor K p 2 0) =
      fun p => (K 2 0*p 0-K 2 1*p 1)/radialDistance p := by
    funext p
    simp [rotatedCylinderTensor,cylinderAxes,radialDistance,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,div_eq_mul_inv]
    ring
  have e1 : (fun p : V => rotatedCylinderTensor K p 2 1) =
      fun p => (K 2 0*p 1+K 2 1*p 0)/radialDistance p := by
    funext p
    simp [rotatedCylinderTensor,cylinderAxes,radialDistance,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,div_eq_mul_inv]
    ring
  have e2 : (fun p : V => rotatedCylinderTensor K p 2 2) = fun _ => K 2 2 := by
    funext p
    simp [rotatedCylinderTensor,cylinderAxes,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  have dr := distance_derivative hy
  have x := (proj 0).hasFDerivAt (x := y)
  have u := (proj 1).hasFDerivAt (x := y)
  have inv := (hasDerivAt_inv hp.ne').comp_hasFDerivAt y dr
  have dx := (((x.const_mul (K 2 0)).sub (u.const_mul (K 2 1))).mul inv).fderiv
  have du := (((u.const_mul (K 2 0)).add (x.const_mul (K 2 1))).mul inv).fderiv
  unfold divergence
  rw [Fin.sum_univ_three,e0,e1,e2]
  simp only [div_eq_mul_inv]
  change fderiv ℝ _ y (basisVector 0)+fderiv ℝ _ y (basisVector 1)+_ = _
  rw [show fderiv ℝ (fun p : V => (K 2 0*p 0-K 2 1*p 1)*(radialDistance p)⁻¹) y = _ from dx,
    show fderiv ℝ (fun p : V => (K 2 0*p 1+K 2 1*p 0)*(radialDistance p)⁻¹) y = _ from du]
  simp [proj,basisVector,← show ρ = radialDistance y from rfl,← show ρ = Real.sqrt (radiusSq y) from rfl]
  change _ = K 2 0 * ρ⁻¹
  field_simp [hp.ne']
  ring_nf
  linear_combination (norm := ring_nf) 4 * ρ^5 * K 2 0 * hs

private theorem divergence_height_translation (K : Mat) (y : V) (s : ℝ) :
    divergence (rotatedCylinderTensor K) (y+![0,0,s]) = divergence (rotatedCylinderTensor K) y := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  let entry := fun q : V => rotatedCylinderTensor K q i j
  have shift : (fun q : V => entry (q+![0,0,s])) = entry := by
    funext q
    have axes : cylinderAxes (q+![0,0,s]) = cylinderAxes q := by
      simp only [cylinderAxes,radiusSq,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.head_cons,add_zero]
    simp only [entry,rotatedCylinderTensor,axes]
  change fderiv ℝ entry (y+![0,0,s]) _ = _
  rw [← fderiv_comp_add_right (f := entry) (x := y) ![0,0,s],shift]

/-- The axial component of the force has a Cartesian differential in
every direction away from the axis. -/
theorem axial_force_differential (K : Mat) {y : V} (hy : 0 < radiusSq y) (v : V) :
    fderiv ℝ (fun p => divergence (rotatedCylinderTensor K) p 2) y v =
      -(K 2 0)*(y 0*v 0+y 1*v 1)/(Real.sqrt (radiusSq y))^3 := by
  let ρ := radialDistance y
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hy
  have cont : Continuous radiusSq := (continuous_apply 0 |>.mul (continuous_apply 0)).add
    ((continuous_apply 1).mul (continuous_apply 1))
  have nh := cont.continuousAt.eventually (lt_mem_nhds hy)
  have eq : (fun p => divergence (rotatedCylinderTensor K) p 2) =ᶠ[𝓝 y]
      (fun p => K 2 0*(radialDistance p)⁻¹) :=
    nh.mono fun p hp => by simpa [div_eq_mul_inv] using rotated_tensor_axial_divergence K hp
  have dh := (((hasDerivAt_inv hρ.ne').comp_hasFDerivAt y (distance_derivative hy)).const_mul (K 2 0)).fderiv
  rw [eq.fderiv_eq,show fderiv ℝ (fun p => K 2 0*(radialDistance p)⁻¹) y = _ from dh]
  simp [proj,← show ρ = radialDistance y from rfl,← show ρ = Real.sqrt (radiusSq y) from rfl]
  field_simp [hρ.ne']
  ring

/-- Each component of the force for a constant cylindrical matrix has
zero axial derivative. Translation invariance holds at every height. -/
theorem force_height_partial_zero (K : Mat) (y : V) (i : Fin 3) :
    partialD 2 (fun p => divergence (rotatedCylinderTensor K) p i) y = 0 := by
  let F := fun p => divergence (rotatedCylinderTensor K) p i
  by_cases diff : DifferentiableAt ℝ F y
  · let γ := fun s : ℝ => y+![0,0,s]
    have line : HasDerivAt γ (basisVector 2) 0 := by
      have dz : HasDerivAt (fun s : ℝ => (![0,0,s] : V)) (basisVector 2) 0 := by
        apply hasDerivAt_pi.mpr
        intro j
        fin_cases j <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
      exact dz.const_add y
    have base : γ 0=y := by ext j; fin_cases j <;> simp [γ] <;> rfl
    have d := (base.symm ▸ diff).hasFDerivAt.comp_hasDerivAt 0 line
    have constant : F ∘ γ = fun _ => F y := funext fun s => congrFun (divergence_height_translation K y s) i
    rw [constant,base] at d
    exact d.unique (hasDerivAt_const _ _)
  · exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector 2)) (fderiv_zero_of_not_differentiableAt diff)

/-- Closedness of the Cartesian trace force in just the x,z directions at
(1,0,0) eliminates the axial–radial entry of a constant cylindrical tensor. -/
theorem closed_rotated_tensor_no_shear (K : Mat)
    (closed : let o : V := ![1,0,0]
      partialD 0 (fun y => divergence (rotatedCylinderTensor K) y 2) o =
      partialD 2 (fun y => divergence (rotatedCylinderTensor K) y 0) o) : K 2 0 = 0 := by
  have dx := axial_force_differential K (y := ![1,0,0]) (by norm_num [radiusSq]) (basisVector 0)
  have dz := force_height_partial_zero K ![1,0,0] 0
  dsimp only at closed
  rw [dz] at closed
  simp [radiusSq,basisVector] at dx
  unfold partialD at closed
  linarith

end
end Ericksen.Plane.Meridian
