import Ericksen.SphericalRadialFactor

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Spherical part of B.4 and B.5. Proper rotational invariance of the actual inverse
metric on a germ away from the center gives a single center, a proper orthogonal
matrix, and a nonzero smooth function of squared radius on that physical germ. -/
theorem physical_spherical_inverse_orbit {c : Chart} {z C : V} (hz : z∈c.target) (off : z≠C)
    (action : inverseRulerAction c z (fun φ => φ.Q.det=1 ∧ φ.act C=C)) :
    ∃ (D : V) (Q : Mat) (a : ℝ→ℝ), Q.transpose*Q=1 ∧ Q.det=1 ∧
      ContDiffAt ℝ ∞ a (dot (z-C) (z-C)) ∧ ∀ᶠ y in 𝓝 z,
      a (dot (y-C) (y-C))≠0 ∧ inverseCoord c y=D+a (dot (y-C) (y-C)) • Q.mulVec (y-C) := by
  obtain ⟨D,Q,orth,det,actions⟩:=physical_spherical_orbit_axes hz off action
  let f:=inverseCoord c
  let g:=fun y=>Q.transpose.mulVec (f y-D)
  have sf (y : V) (hy : y∈c.target) : ContDiffAt ℝ ∞ f y:=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have smooth : ContDiffAt ℝ ∞ g z:=by
    simpa only [Function.comp_def,Cartesian.linear_apply,g] using
      ((Cartesian.linear Q.transpose).contDiff.contDiffAt.comp z ((sf z hz).sub contDiffAt_const))
  have df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y:=Filter.mem_of_superset (c.openTarget.mem_nhds hz)
    fun y hy=>(sf y hy).differentiableAt (by decide)
  obtain ⟨a,sa,factor⟩:=smooth_spherical_radial_factor off smooth (spherical_aligned_derivatives orth det df actions)
  refine ⟨D,Q,a,orth,det,sa,?_⟩
  filter_upwards [factor,actions,c.openTarget.mem_nhds hz,continuousAt_id.eventually_ne off] with y eq ang hy away
  have back := congrArg Q.mulVec eq
  change Q.mulVec (Q.transpose.mulVec (f y-D))=_ at back
  rw [mulVec_mulVec,mul_eq_one_comm.mp orth,one_mulVec,mulVec_smul] at back
  refine ⟨?_,by change f y=_; rw [←back];abel⟩
  intro zero
  rw [zero,zero_smul] at back
  change y ≠ C at away
  apply away
  apply sub_eq_zero.mp
  apply zero_basis_rotations
  intro i
  apply inverse_coord_derivative_injective c hy
  rw [map_zero,ang,show inverseCoord c y-D=0 from back,map_zero]
end
end Ericksen.Variable
