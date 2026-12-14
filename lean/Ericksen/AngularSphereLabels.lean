import Ericksen.AngularFundamentalDomain
import Ericksen.TwistingSpectralPole
import Ericksen.PhysicalPairedPoleAlternative
import Mathlib.Analysis.Convex.Contractible

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes Metric
local notation "𝕊" => {x : V // dot x x=1}

/-- Spatial unit-sphere position for arbitrary colatitude and longitude in an orthogonal ruler. -/
def angularSphereMap (U : Mat) (ort : U.transpose*U=1) : C(ℝ×ℝ,𝕊)  := by
  have unit (z : ℝ×ℝ) : dot (regularShellMark 0 U z) (regularShellMark 0 U z)=1 := by
    simpa [regularShellMark,shellPoint] using sphere_row_dot (polar_directions_orthogonal U ort z.1 z.2) 0 0
  exact ⟨fun z=>⟨regularShellMark 0 U z,unit z⟩,(regular_shell_mark_smooth 0 U).continuous.subtype_mk unit⟩

/-- On the closed angular rectangle the shell parametrization is a quotient map, including at the seam and poles. -/
theorem closed_angular_sphere_quotient (U : Mat) (ort : U.transpose*U=1) :
    IsQuotientMap (fun z : sphereWorkDomain=>angularSphereMap U ort z.val) := by
  have cont := (angularSphereMap U ort).continuous.comp (continuous_subtype_val (p:=fun z=>z∈sphereWorkDomain))
  letI : CompactSpace sphereWorkDomain := by unfold sphereWorkDomain; infer_instance
  apply cont.isClosedMap.isQuotientMap cont
  intro x
  have away : x.val≠0 := by intro e;have h:=x.property;rw [e] at h;norm_num [dot] at h
  obtain ⟨z,mem,read⟩ := spin_chart_closed_cover 0 x.val U 0 ort away
  have time : centeredLogRadius 0 x.val=0 := by simp [centeredLogRadius,coneRadius,x.property]
  rw [time,spin_shell_zero] at read
  exact ⟨⟨z,mem⟩,Subtype.ext read⟩

/-- Cartesian equality in one rotated ruler recovers colatitude throughout the closed interval.
At interior colatitudes it also recovers both trigonometric longitude readings. -/
theorem angular_sphere_fiber (U : Mat) (ort : U.transpose*U=1) {a b : ℝ×ℝ}
    (ha : a.1∈Icc 0 Real.pi) (hb : b.1∈Icc 0 Real.pi)
    (eq : angularSphereMap U ort a=angularSphereMap U ort b) :
    a.1=b.1 ∧ (a.1∈Ioo 0 Real.pi → Real.cos a.2=Real.cos b.2 ∧ Real.sin a.2=Real.sin b.2) := by
  have v:=congrArg (fun x : 𝕊=>U.transpose.mulVec x.val) eq
  change U.transpose.mulVec (regularShellMark 0 U a)=U.transpose.mulVec (regularShellMark 0 U b) at v
  simp only [regularShellMark,shellPoint,one_smul,zero_add,mulVec_mulVec,ort,one_mulVec] at v
  have lat:=Real.injOn_cos ha hb (show Real.cos a.1=Real.cos b.1 from congrFun v 2)
  refine ⟨lat,fun h=>?_⟩
  have nz:=(Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  have co : Real.sin a.1*Real.cos a.2=Real.sin b.1*Real.cos b.2:=congrFun v 0
  have si : Real.sin a.1*Real.sin a.2=Real.sin b.1*Real.sin b.2:=congrFun v 1
  rw [←lat] at co si
  exact ⟨mul_left_cancel₀ nz co,mul_left_cancel₀ nz si⟩

/-- At a pole the Cartesian mark is independent of longitude. -/
theorem angular_sphere_pole (U : Mat) (ort : U.transpose*U=1) {e : ℝ} (pole : e=0 ∨ e=Real.pi) (t : ℝ) :
    angularSphereMap U ort (e,t)=angularSphereMap U ort (e,0) := by
  apply Subtype.ext
  change regularShellMark 0 U (e,t)=regularShellMark 0 U (e,0)
  have row : polarDirections e t 0=polarDirections e 0 0 := by
    funext j;rcases pole with rfl|rfl <;> fin_cases j <;> simp [polarDirections]
  simp only [regularShellMark,shellPoint,row]

/-- An off-axis mark on the unit sphere determines a positive spin speed, a proper ruler,
and a lifted label in its actual open angular strip. -/
theorem off_axis_unit_label (Y : Generator 1) (x : 𝕊) (off : Y.rotation x.val≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1),U.det=1 ∧
      0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ x=angularSphereMap U ort b.val := by
  obtain ⟨U,r,ω,b,ort,det,spin,pω,pr,mark⟩:=off_axis_material_label Y 0 x.val (by simpa using off)
  have m : x.val=r • (angularSphereMap U ort b.val).val := by simpa [angularSphereMap,regularShellMark,materialShellMark,shellPoint] using mark
  have unit:=(angularSphereMap U ort b.val).property
  have eq:=x.property
  change dotProduct x.val x.val=1 at eq
  rw [m,smul_dotProduct,dotProduct_smul] at eq
  change r*(r*dot _ _)=1 at eq
  rw [unit] at eq
  have one : r=1:=by nlinarith
  exact ⟨U,ω,b,ort,det,pω,spin,Subtype.ext (by simpa [one] using m)⟩
end
end Ericksen.Plane.Dilation
