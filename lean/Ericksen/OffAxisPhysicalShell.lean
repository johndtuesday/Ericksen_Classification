import Ericksen.PhysicalShellPoisson
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Every Cartesian point off the third axis has ordinary spherical
coordinates of positive radius and strictly positive sine of colatitude. -/
theorem polar_directions_cover (v : V) (off : crossProduct (basisVector 2) v≠0) :
    ∃ r θ φ : ℝ,0<r ∧ 0<Real.sin θ ∧ v=r • polarDirections θ φ 0 := by
  let h : ℂ:=⟨v 0,v 1⟩
  have nh : h≠0:=by
    intro e
    have e0 : v 0=0:=congrArg Complex.re e
    have e1 : v 1=0:=congrArg Complex.im e
    apply off;ext i;fin_cases i <;> simp [crossProduct,basisVector,e0,e1]
  let m : ℂ:=⟨v 2,‖h‖⟩
  have hm : 0<‖h‖:=norm_pos_iff.mpr nh
  have nm : m≠0:=by intro e;exact hm.ne' (congrArg Complex.im e)
  have sm : ‖m‖*Real.sin m.arg=‖h‖:=Complex.norm_mul_sin_arg m
  refine ⟨‖m‖,m.arg,h.arg,norm_pos_iff.mpr nm,?_,?_⟩
  · rw [Complex.sin_arg];exact div_pos hm (norm_pos_iff.mpr nm)
  · ext i;fin_cases i
    · change v 0=‖m‖*(Real.sin m.arg*Real.cos h.arg)
      rw [←mul_assoc,sm,Complex.norm_mul_cos_arg]
    · change v 1=‖m‖*(Real.sin m.arg*Real.sin h.arg)
      rw [←mul_assoc,sm,Complex.norm_mul_sin_arg]
    · exact (Complex.norm_mul_cos_arg m).symm

/-- From an off-axis velocity in the original physical coordinates one
gets an aligned proper ruler and an actual nonpolar shell representation.
The axis may be translated and the dilation center need not lie in the germ. -/
theorem off_axis_shell_exists (Y : Generator 1) (p x : V) (off : Y.rotation (x-p)≠0) :
    ∃ (U : Mat) (r θ φ ω : ℝ),U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      0<ω ∧ 0<r ∧ 0<Real.sin θ ∧ x=shellPoint p U r θ φ := by
  let s:=sphereRotation 0 Y.spin
  have sspin : s.spin=Y.spin:=by simp only [s,sphereRotation,killingData_spin]
  have nspin : s.spin≠0:=by rw [sspin];intro e;apply off;rw [Y.rotation_eq_cross,e];simp
  have pure : dot s.spin s.translation=0:=by simp [s,sphereRotation,KillingData.generator,dot]
  have os : s.field (x-p)≠0:=by simpa [s,sphere_rotation_field,Y.rotation_eq_cross] using off
  obtain ⟨pose,ω,_,hω,_,_,align,_⟩:=pure_rotation_pose s (x-p) nspin pure os
  rw [sspin] at align
  let U:=pose.Q;let v:=U.transpose.mulVec (x-p)
  have back : U.mulVec v=x-p:=by rw [show v=U.transpose.mulVec (x-p) from rfl,mulVec_mulVec,mul_eq_one_comm.mp pose.unit,one_mulVec]
  have ov : crossProduct (basisVector 2) v≠0:=by
    intro e;apply off
    rw [Y.rotation_eq_cross,align,←back,LinearMap.map_smul,LinearMap.smul_apply,proper_cross_image U pose.unit pose.proper, e,mulVec_zero,smul_zero]
  obtain ⟨r,θ,φ,hr,ns,vv⟩:=polar_directions_cover v ov
  refine ⟨U,r,θ,φ,ω,pose.unit,pose.proper,align,hω,hr,ns,?_⟩
  unfold shellPoint;rw [←mulVec_smul,←vv,back];abel

/-- The local shell PDE supplies a solution in actual regular coordinates
at every nearby point with nonzero angular velocity. -/
theorem off_axis_shell_poisson (Q : V → ℝ) (Y : Generator 1) (p x : V) (K : ℝ)
    (data : shellPoissonGerm Q Y p x K) :
    ∀ᶠ z in 𝓝 x,Y.rotation (z-p)≠0 → ∃ (U : Mat) (r θ φ ω : ℝ),
      U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ 0<ω ∧ 0<r ∧
      0<Real.sin θ ∧ z=shellPoint p U r θ φ ∧ shellOperator ω (shellProfile Q p U r) θ φ=K := by
  filter_upwards [data] with z h
  intro off
  obtain ⟨U,r,θ,φ,ω,o,d,a,n,hr,hs,e⟩:=off_axis_shell_exists Y p z off
  exact ⟨U,r,θ,φ,ω,o,d,a,n,hr,hs,e,h U r θ φ ω o d a hr hs.ne' e⟩
end
end Ericksen.Plane.Dilation
