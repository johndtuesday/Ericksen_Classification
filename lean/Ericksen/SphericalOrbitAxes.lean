import Ericksen.SphericalKillingCenter
import Ericksen.ProperSphericalDevelopment

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Equality of the three basis rotation velocities determines the intertwining
law for every angular velocity at the same point. -/
theorem rotation_basis_ext {J : V →L[ℝ] V} {Q : Mat} {w v : V}
    (h : ∀ i : Fin 3,J (crossProduct (basisVector i) w)=crossProduct (Q.mulVec (basisVector i)) v)
    (a : V) : J (crossProduct a w)=crossProduct (Q.mulVec a) v := by
  let A : V →ₗ[ℝ] V := J.toLinearMap.comp (crossProduct.flip w)
  let B : V →ₗ[ℝ] V := (crossProduct.flip v).comp Q.mulVecLin
  change A a=B a
  have e (i : Fin 3) : A (basisVector i)=B (basisVector i):=h i
  rw [←basis_sum a,map_sum,map_sum]
  simp only [map_smul,e]

/-- The actual inverse placement intertwines all rotations about one current
center with rotations about a single reference center in a fixed proper frame.
The neighborhood works simultaneously for every angular velocity. -/
theorem physical_spherical_orbit_axes {c : Chart} {z C : V} (hz : z∈c.target) (off : z≠C)
    (action : inverseRulerAction c z (fun φ => φ.Q.det=1 ∧ φ.act C=C)) :
    ∃ (D : V) (Q : Mat), Q.transpose*Q=1 ∧ Q.det=1 ∧
      ∀ᶠ y in 𝓝 z,∀ a : V,fderiv ℝ (inverseCoord c) y (crossProduct a (y-C))=
        crossProduct (Q.mulVec a) (inverseCoord c y-D) := by
  obtain ⟨P,R,S,c₀,c₁,c₂,push⟩:=proper_spherical_triple action
  rcases simultaneous_rotation_center c₀ c₁ c₂ with ⟨p,r,s⟩ | ⟨D,Q,orth,det,law⟩
  · exfalso
    apply off
    apply sub_eq_zero.mp
    apply zero_basis_rotations
    intro i
    apply inverse_coord_derivative_injective c hz
    have zero : (![P,R,S] i).field (inverseCoord c z)=0 := by
      rw [p,r,s];fin_cases i <;> simp [KillingData.field]
    rw [map_zero,push.self_of_nhds i,zero]
  · refine ⟨D,Q,orth,det,?_⟩
    filter_upwards [push] with y eq
    exact rotation_basis_ext (fun i => (eq i).trans (law i _))

/-- In the recovered frame and origin the inverse placement has the usual
angular derivative law, with the same angular vector on both sides. -/
theorem spherical_aligned_derivatives {f : V → V} {z C D : V} {Q : Mat}
    (orth : Q.transpose*Q=1) (det : Q.det=1)
    (df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y)
    (law : ∀ᶠ y in 𝓝 z,∀ a : V,fderiv ℝ f y (crossProduct a (y-C))=crossProduct (Q.mulVec a) (f y-D)) :
    let g := fun y => Q.transpose.mulVec (f y-D)
    ∀ᶠ y in 𝓝 z,∀ a : V,fderiv ℝ g y (crossProduct a (y-C))=crossProduct a (g y) := by
  dsimp only
  filter_upwards [df,law] with y d eq a
  have h := (Cartesian.linear Q.transpose).hasFDerivAt.comp y (d.hasFDerivAt.sub_const D)
  change fderiv ℝ ((Cartesian.linear Q.transpose) ∘ fun x=>f x-D) y _=_ at *
  rw [h.fderiv,ContinuousLinearMap.comp_apply,Cartesian.linear_apply,eq]
  have qt : Q.transpose.transpose*Q.transpose=1 := by rw [transpose_transpose,mul_eq_one_comm.mp orth]
  rw [←proper_cross_image Q.transpose qt (Q.det_transpose.trans det),mulVec_mulVec,orth,one_mulVec]
end
end Ericksen.Variable
