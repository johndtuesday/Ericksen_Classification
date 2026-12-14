import Ericksen.EulerMismatchPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- A continuous angular vector field with nonpositive integrated squared
norm is identically zero, including at both poles and along the longitude seam. -/
theorem sphere_square_rigidity (m : ℝ×ℝ→V) (ct : Continuous m)
    (sign : (∫ z in sphereWorkDomain,Real.sin z.1*dot (m z) (m z))≤0) :
    ∀ z∈sphereWorkDomain,m z=0 := by
  let W:=fun z : ℝ×ℝ=>Real.sin z.1*dot (m z) (m z)
  let O:=(Ioo 0 Real.pi) ×ˢ (Ioo 0 (2*Real.pi))
  have op : IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
  have sub : O⊆sphereWorkDomain:=sphere_work_domain_closure ▸ subset_closure
  have cw : Continuous W:=(Real.continuous_sin.comp continuous_fst).mul
    (continuous_finset_sum _ fun i _=>((continuous_apply i |>.comp ct).mul (continuous_apply i |>.comp ct)))
  have nn (z : ℝ×ℝ) (hz : z∈sphereWorkDomain) : 0≤W z:=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1 hz.2.1) (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
  have ae : 0≤ᵐ[volume.restrict sphereWorkDomain] W:=(ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall nn)
  have zero : (∫ z in sphereWorkDomain,W z)=0:=le_antisymm sign (integral_nonneg_of_ae ae)
  have ig : IntegrableOn W sphereWorkDomain:=cw.continuousOn.integrableOn_compact isCompact_Icc
  have aez:=(integral_eq_zero_iff_of_nonneg_ae ae ig).mp zero
  have onO : EqOn W 0 O:=Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset sub aez) op cw.continuousOn continuousOn_const
  have vanish : O⊆{z | m z=0}:=by
    intro z hz
    have val : Real.sin z.1*dotProduct (m z) (m z)=0:=onO hz
    exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp val).resolve_left (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne')
  rw [←sphere_work_domain_closure]
  exact closure_minimal vanish (isClosed_eq ct continuous_const)

/-- Nonpositive physical pressure work forces the two centered radial
velocities to match pointwise on the complete regular unit sphere. -/
theorem nonpositive_pressure_work_matches_euler (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z))
    (law : ∀ z,∀ᶠ y in 𝓝 (regularShellMark q U z),fderiv ℝ F y (Y.field y)=D.field (F y))
    (data : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (chartJac F x).det=1 ∧ (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x)
    (sign : (∫ z in sphereWorkDomain,let x:=regularShellMark q U z;Real.sin z.1*fderiv ℝ P x (eulerMismatchField F q p x))≤0) :
    ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z;fderiv ℝ F x (x-q)=F x-p := by
  let m:=fun z : ℝ×ℝ=>angularMismatch D ω (vectorShellProfile F q p U) z.1 z.2
  have eq:=regular_sphere_pressure_work F P Y D q p U ω cy cd ort det spin reg law data
  have small : (∫ z in sphereWorkDomain,Real.sin z.1*dot (m z) (m z))≤0:=by
    change _=3*(∫ z in sphereWorkDomain,Real.sin z.1*dot (m z) (m z)) at eq;linarith
  have vanish:=sphere_square_rigidity m (regular_mismatch_continuous F D q p U ω reg) small
  intro z hz
  exact sub_eq_zero.mp ((physical_euler_mismatch F Y D q p U ω z.1 z.2 cy cd ort det spin
    ((reg z).differentiableAt (by decide)) (law z).self_of_nhds).trans (vanish z hz))

end
end Ericksen.Plane.Dilation
