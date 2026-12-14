import Ericksen.WholeCoverAxialSymmetry

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A normalized physical shell has a bounded smooth lift if a C³
constant-source solution on the full unwrapped strip agrees with it on a
two-dimensional neighborhood of the specified angular mark. -/
def hasMixedShellLift (Q : V → ℝ) (p : V) (U : Mat) (r ω K s t : ℝ) : Prop :=
  ∃ (q : ℝ → ℝ → ℝ) (C : ℝ),shellCoverSolution q ω K C ∧
    (∀ z∈shellStrip,ContDiffAt ℝ 3 (Function.uncurry q) z) ∧
    Function.uncurry (shellProfile Q p U r) =ᶠ[𝓝 (s,t)] Function.uncurry q

/-- In a proper spin-aligned ruler the actual Cartesian rotation reading
of dQ is r²ω times the normalized shell's ordinary longitude derivative. -/
theorem shell_spin_differential (Q : V → ℝ) (Y : Generator 1) (p : V) (U : Mat) (r ω s t : ℝ)
    (ort : U.transpose*U=1) (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (nr : r≠0)
    (reg : ContDiffAt ℝ 2 Q (shellPoint p U r s t)) :
    let x:=shellPoint p U r s t
    fderiv ℝ Q x (Y.rotation (x-p))=r^2*ω*shellP (shellProfile Q p U r) s t := by
  intro x
  let L:=r • Cartesian.linear U;let E:=polarDirections s t
  have pt (b : ℝ) : shellPoint p U r s b=p+L (polarDirections s b 0):=by simp [shellPoint,L,Cartesian.linear_apply]
  have diff : x-p=L (E 0):=by dsimp only [x];rw [pt];abel
  have sx : Y.rotation (x-p)=ω • L (Real.sin s • E 2):=by
    rw [diff,shell_rotation_read Y U r ω ort proper spin,(polar_spin_actions s t).1]
  rw [pt] at reg
  have az:=(shell_azimuth_derivatives Q p L s t reg).1
  have pr : shellP (shellProfile Q p U r) s t=(r^2)⁻¹*fderiv ℝ Q x (L (Real.sin s • E 2)):=by
    change deriv (fun b=>(r^2)⁻¹*Q (shellPoint p U r s b)) t=_
    simp_rw [pt];rw [deriv_const_mul_field,az]
    rw [show x=p+L (E 0) from pt t]
  rw [pr,sx,map_smul,smul_eq_mul];field_simp [nr];ring

/-- The full-cover obstruction restricts to the original physical
shell germ. The specified spin reading vanishes at its Cartesian mark. -/
theorem mixed_shell_lift_spin_zero (Q : V → ℝ) (Y : Generator 1) (p : V) (U : Mat) (r ω K s t : ℝ)
    (ort : U.transpose*U=1) (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (nr : r≠0) (nw : ω≠0) (hs : s∈Ioo 0 Real.pi) (reg : ContDiffAt ℝ 2 Q (shellPoint p U r s t))
    (lifted : hasMixedShellLift Q p U r ω K s t) :
    let x:=shellPoint p U r s t
    fderiv ℝ Q x (Y.rotation (x-p))=0 := by
  intro x
  obtain ⟨q,C,data,smooth,agree⟩:=lifted
  have path : Tendsto (fun a : ℝ=>(s,a)) (𝓝 t) (𝓝 (s,t)):=tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto
  have line : shellProfile Q p U r s =ᶠ[𝓝 t] q s:=path.eventually agree
  have equal : shellP (shellProfile Q p U r) s t=shellP q s t:=line.deriv_eq
  rw [shell_spin_differential Q Y p U r ω s t ort proper spin nr reg,equal,(whole_cover_axial_symmetry nw data smooth s hs t).1,mul_zero]

/-- When the physical Euler law holds, axial symmetry gives the ordinary
degree-two radial reading at the same mark about its specified center. -/
theorem mixed_shell_lift_radial (Q : V → ℝ) (Y : Generator 1) (p : V) (U : Mat) (r ω K s t : ℝ)
    (cen : Y.field p=0) (ort : U.transpose*U=1) (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (nr : r≠0) (nw : ω≠0) (hs : s∈Ioo 0 Real.pi) (reg : ContDiffAt ℝ 2 Q (shellPoint p U r s t))
    (lifted : hasMixedShellLift Q p U r ω K s t)
    (eu : let x:=shellPoint p U r s t;fderiv ℝ Q x (Y.field x)=2*Q x) :
    let x:=shellPoint p U r s t;fderiv ℝ Q x (x-p)=2*Q x := by
  intro x
  change fderiv ℝ Q x (Y.field x)=2*Q x at eu
  have zero:=mixed_shell_lift_spin_zero Q Y p U r ω K s t ort proper spin nr nw hs reg lifted
  rw [proper_centered_velocity Y p x cen,map_add,zero,add_zero] at eu;exact eu
end
end Ericksen.Plane.Dilation
