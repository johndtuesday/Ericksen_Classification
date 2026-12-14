import Ericksen.SphereWorkCurrents

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Cartesian unit-shell coordinate map on the entire parameter plane. -/
def regularShellMark (q : V) (U : Mat) (z : ℝ×ℝ) := shellPoint q U 1 z.1 z.2

/-- Actual Cartesian derivative applied to a rotated unit polar-frame row. -/
def physicalShellRow (F : V→V) (q : V) (U : Mat) (i : Fin 3) (z : ℝ×ℝ) : V :=
  fderiv ℝ F (regularShellMark q U z) (U.mulVec (polarDirections z.1 z.2 i))

/-- Each rotated polar-frame row is smooth as a function of both real angles. -/
theorem regular_shell_frame_smooth (U : Mat) (i : Fin 3) :
    ContDiff ℝ 2 (fun z : ℝ×ℝ=>U.mulVec (polarDirections z.1 z.2 i)) := by
  apply (Cartesian.linear U).contDiff.comp
  apply contDiff_pi.mpr;intro j;fin_cases i <;> fin_cases j <;> simp [polarDirections]
  all_goals first | exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd) | exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd) | exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd) | exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd) | exact Real.contDiff_cos.comp contDiff_fst | exact Real.contDiff_cos.comp contDiff_snd | exact (Real.contDiff_sin.comp contDiff_fst).neg | exact (Real.contDiff_sin.comp contDiff_snd).neg | exact contDiff_const

/-- The angular unit-shell coordinates remain smooth at the two marked poles. -/
theorem regular_shell_mark_smooth (q : V) (U : Mat) : ContDiff ℝ 2 (regularShellMark q U) := by
  change ContDiff ℝ 2 (fun z : ℝ×ℝ=>q+(1:ℝ) • U.mulVec (polarDirections z.1 z.2 0))
  simpa only [one_smul] using
    (contDiff_const.add (regular_shell_frame_smooth U 0) : ContDiff ℝ 2 (fun z : ℝ×ℝ=>q+U.mulVec (polarDirections z.1 z.2 0)))

/-- Smoothness of the physical unit-azimuth row follows directly by composing
the Cartesian derivative with the shell. There is no division by sin θ at a pole. -/
theorem physical_shell_row_regular (F : V→V) (q : V) (U : Mat) (i : Fin 3) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 F (regularShellMark q U z)) :
    ContDiffAt ℝ 1 (physicalShellRow F q U i) z :=
  ((reg.fderiv_right (m:=1) (by decide)).comp z ((regular_shell_mark_smooth q U).of_le (by decide)).contDiffAt).clm_apply
    (((regular_shell_frame_smooth U i).of_le (by decide)).contDiffAt)

/-- First meridional and longitudinal rows are the Cartesian derivative applied
to their actual shell velocities, including the sine in the longitude row. -/
theorem physical_shell_angular_rows (F : V→V) (q p : V) (U : Mat) (z : ℝ×ℝ)
    (df : DifferentiableAt ℝ F (regularShellMark q U z)) :
    let h:=Function.uncurry (vectorShellProfile F q p U)
    angularRow h (1,0) z=physicalShellRow F q U 1 z ∧
      angularRow h (0,1) z=Real.sin z.1 • physicalShellRow F q U 2 z := by
  intro h
  let x:=regularShellMark q U z
  have jac : HasFDerivAt h (fderiv ℝ h z) z:=((df.comp z ((regular_shell_mark_smooth q U).differentiable (by decide) z)).sub_const p).hasFDerivAt
  have s1:HasDerivAt (fun u : ℝ=>(u,z.2)) (1,0) z.1:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have s2:HasDerivAt (fun u : ℝ=>(z.1,u)) (0,1) z.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have d1: HasDerivAt (fun s=>shellPoint q U 1 s z.2) (U.mulVec (polarDirections z.1 z.2 1)) z.1:=by
    simpa [shellPoint,Cartesian.linear_apply,Function.comp_def] using
      (((Cartesian.linear U).hasFDerivAt.comp_hasDerivAt z.1 (polar_meridian_jets z.1 z.2).1).const_add q)
  have d2: HasDerivAt (fun t=>shellPoint q U 1 z.1 t) (Real.sin z.1 • U.mulVec (polarDirections z.1 z.2 2)) z.2:=by
    simpa [shellPoint,Function.comp_def,map_smul,Cartesian.linear_apply] using
      (((Cartesian.linear U).hasFDerivAt.comp_hasDerivAt z.2 (polar_azimuth_jets z.1 z.2).1).const_add q)
  have a1:=jac.comp_hasDerivAt z.1 s1
  have a2:=(df.hasFDerivAt.comp_hasDerivAt z.1 d1).sub_const p
  have a:=a1.unique a2
  have b1:=jac.comp_hasDerivAt z.2 s2
  have b2:=(df.hasFDerivAt.comp_hasDerivAt z.2 d2).sub_const p
  have b:=b1.unique b2
  exact ⟨a,b.trans (map_smul ..)⟩

/-- The shell point and every polar frame row return to exactly the same
Cartesian values after one full turn in longitude. -/
theorem polar_frame_period (s t : ℝ) :
    polarDirections s (t+2*Real.pi)=polarDirections s t := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [polarDirections]

/-- The regularized work current has identical longitude edges on a full turn
and zero meridional edges at both poles, for a single Cartesian placement. -/
theorem sphere_work_boundary (F : V→V) (D : Generator 1) (q p : V) (U : Mat) (ω : ℝ)
    (reg : ∀ z,DifferentiableAt ℝ F (regularShellMark q U z)) :
    let J:=sphereWorkFlux D ω (Function.uncurry (vectorShellProfile F q p U)) (physicalShellRow F q U 2)
    (∀ s t,(J (s,t+2*Real.pi)).2=(J (s,t)).2) ∧ (∀ t,(J (0,t)).1=0 ∧ (J (Real.pi,t)).1=0) := by
  intro J;constructor
  · intro s t
    dsimp only [J,sphereWorkFlux]
    rw [(physical_shell_angular_rows F q p U _ (reg _)).1,(physical_shell_angular_rows F q p U _ (reg _)).2,
      (physical_shell_angular_rows F q p U (s,t) (reg _)).1,(physical_shell_angular_rows F q p U (s,t) (reg _)).2]
    simp only [physicalShellRow,regularShellMark,shellPoint,Function.uncurry,vectorShellProfile,polar_frame_period]
  · intro t;simp [J,sphereWorkFlux]

end
end Ericksen.Plane.Dilation
