import Ericksen.MaterialFramedPath
import Ericksen.ShellCoverData

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- Physical material point of an unwrapped spherical label. -/
def materialShellMark (q : V) (U : Mat) (ρ : ℝ) (z : shellStrip) : V :=
  shellPoint q U ρ z.val.1 z.val.2

/-- The three polar frame rows vary continuously on the entire strip. -/
theorem material_polar_rows (U : Mat) (i : Fin 3) :
    Continuous fun z : shellStrip=>U.mulVec (polarDirections z.val.1 z.val.2 i) := by
  apply (Cartesian.linear U).continuous.comp
  apply continuous_pi;intro j
  have a : Continuous (fun z : shellStrip=>z.val.1) := continuous_fst.comp continuous_subtype_val
  have b : Continuous (fun z : shellStrip=>z.val.2) := continuous_snd.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> simp [polarDirections] <;> fun_prop

/-- Continuity of the material basepoint map on unwrapped labels. -/
theorem material_shell_mark_continuous (q : V) (U : Mat) (ρ : ℝ) : Continuous (materialShellMark q U ρ) :=
  continuous_const.add ((material_polar_rows U 0).const_smul ρ)

/-- Every label of the spin-aligned strip avoids the material rotation axis
for either nonzero sign of the angular rate. -/
theorem material_shell_off_axis (Y : Generator 1) (q : V) (U : Mat) {ρ ω : ℝ} (hr : 0<ρ)
    (ort : U.transpose*U=1) (proper : U.det=1) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (nonzero : ω≠0) (z : shellStrip) : Y.rotation (materialShellMark q U ρ z-q)≠0 := by
  let θ:=z.val.1;let φ:=z.val.2
  let B : Mat:=fun i=>U.mulVec (polarDirections θ φ i)
  have unit:=sphere_row_dot (polar_directions_orthogonal U ort θ φ) 2 2
  have bne : B 2≠0 := by intro e;change dot (B 2) (B 2)=_ at unit;rw [e] at unit;simp [dot] at unit
  have s : Real.sin θ≠0 := (Real.sin_pos_of_pos_of_lt_pi z.property.1.1 z.property.1.2).ne'
  have sub : materialShellMark q U ρ z-q=(ρ • Cartesian.linear U) (polarDirections θ φ 0) := by simp [materialShellMark,shellPoint,θ,φ,Cartesian.linear_apply]
  rw [sub,shell_rotation_read Y U ρ ω ort proper spin,(polar_spin_actions θ φ).1,map_smul]
  exact smul_ne_zero nonzero (smul_ne_zero s (smul_ne_zero hr.ne' bne))

/-- From a physical material germ at the initial label, every continuous
path on the unwrapped spin-aligned sphere has a continuous lift consisting
of full analytic, physically realized forward germs. -/
theorem material_polar_path {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (U : Mat) {ρ ω : ℝ} (hr : 0<ρ) (ort : U.transpose*U=1) (proper : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (nonzero : ω≠0)
    (p : C(I,shellStrip)) (old : V → V) (seed : materialRealizedAt d c old (materialShellMark c.sourceCenter U ρ (p 0))) :
    ∃ L : C(I,AmbientGerm (id : V → V)),L 0=sheet old (materialShellMark c.sourceCenter U ρ (p 0)) ∧
      ∀ t,(L t).base=materialShellMark c.sourceCenter U ρ (p t) ∧ materialRealizedGerm d c (L t) := by
  let E : I → Mat := fun t i=>U.mulVec (polarDirections (p t).val.1 (p t).val.2 i)
  let x : C(I,V) := ⟨_,(material_shell_mark_continuous c.sourceCenter U ρ).comp p.continuous⟩
  exact material_framed_path pos inj c hr E (fun i=>(material_polar_rows U i).comp p.continuous)
    (fun t=>polar_directions_orthogonal _ ort _ _) x (fun _=>rfl)
    (fun t=>material_shell_off_axis _ _ U hr ort proper spin nonzero (p t)) old seed

end
end Ericksen.Plane.Dilation
