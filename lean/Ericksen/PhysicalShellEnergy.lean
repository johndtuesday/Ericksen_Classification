import Ericksen.ShellRectangleFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- A physical shell profile inherits joint C² regularity in both
unwrapped angular variables on every patch where the Cartesian scalar is C². -/
theorem shell_profile_regular (Q : V → ℝ) (p : V) (U : Mat) (r : ℝ) (z : ℝ × ℝ)
    (reg : ContDiffAt ℝ 2 Q (shellPoint p U r z.1 z.2)) :
    ContDiffAt ℝ 2 (Function.uncurry (shellProfile Q p U r)) z := by
  have dir : ContDiff ℝ 2 (fun y : ℝ × ℝ=>polarDirections y.1 y.2 0):=by
    apply contDiff_pi.mpr;intro i;fin_cases i <;> simp [polarDirections]
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact Real.contDiff_cos.comp contDiff_fst
  have pt : ContDiff ℝ 2 (fun y : ℝ × ℝ=>shellPoint p U r y.1 y.2):=by
    have d:=(Cartesian.linear U).contDiff.comp dir
    simpa only [shellPoint,Cartesian.linear_apply,Function.comp_def] using (contDiff_const.add (d.const_smul r) :
      ContDiff ℝ 2 (fun y : ℝ × ℝ=>p+r • Cartesian.linear U (polarDirections y.1 y.2 0)))
  exact contDiffAt_const.mul (reg.comp z pt.contDiffAt)

/-- The compact rectangle energy law directly for a degree-two Cartesian
Poisson scalar on a spin-aligned physical shell. Different lifts of longitude
are allowed. The entire compact rectangle must map into the physical patch. -/
theorem physical_shell_rectangle (Q : V → ℝ) (Y : Generator 1) (p : V) (U : Mat) (r ω K : ℝ)
    (cen : Y.field p=0) (ort : U.transpose*U=1) (pos : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (hr : 0<r) (a b : ℝ × ℝ) (le : a≤b)
    (ns : ∀ z∈Icc a b,Real.sin z.1≠0)
    (data : ∀ z∈Icc a b,let x:=shellPoint p U r z.1 z.2
      ContDiffAt ℝ 2 Q x ∧ shearLaplacian Q x=K ∧ ∀ᶠ y in 𝓝 x,fderiv ℝ Q y (Y.field y)=2*Q y) :
    let q:=shellProfile Q p U r;let f:=fun s t=>q s t-K/6;let J:=shellCurrents f ω
    (∫ z in Icc a b,5*ω*Real.sin z.1*(deriv (q z.1) z.2)^2)=
      (((∫ s in a.1..b.1,(J (s,b.2)).2)-∫ s in a.1..b.1,(J (s,a.2)).2)+
        ∫ t in a.2..b.2,(J (b.1,t)).1)-∫ t in a.2..b.2,(J (a.1,t)).1 := by
  intro q f J
  have reg (z) (h : z∈Icc a b) : ContDiffAt ℝ 2 (Function.uncurry f) z:=
    (shell_profile_regular Q p U r z (data z h).1).sub contDiffAt_const
  have homogeneous (z) (h : z∈Icc a b) : shellOperator ω f z.1 z.2=0:=by
    obtain ⟨smooth,pois,eu⟩:=data z h
    rw [show shellOperator ω f z.1 z.2=shellOperator ω q z.1 z.2-K from shell_operator_center q ω K _ _,
      local_shell_laplacian Q Y p U r z.1 z.2 ω cen ort pos spin hr.ne' (ns z h) smooth eu,pois,sub_self]
  simpa only [f,deriv_sub_const] using shell_rectangle_energy f ω a b le reg ns homogeneous
end
end Ericksen.Plane.Dilation
