import Ericksen.PolarHemisphereEstimate

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent
open private Ericksen.Plane.planar_smooth from Ericksen.TangentSections

/-- The actual horizontal section in a based zoom, at signed axial height h.
The proper generator is supplied to the reading at evaluation time. -/
def poleSourceSection (δ h : ℝ) : OrbitSection :=
  ⟨⟨0,0,by intro a b;simp [dot]⟩,![0,0,h],δ,sliceMap ∘ planar 1 0⟩

/-- The finite source section restores the physical point with exactly the
specified log-polar coordinates, including at nonzero winding. -/
theorem pole_source_restores {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (x : P) :
    physicalPoint (poleSourceSection δ h) x=tubeLogPosition (poleZoomLabel δ h k (sliceMap x)) :=
  (pole_section_restored pd h k x).symm

/-- Exact derivative columns of the based log-polar section in its Cartesian plane. -/
theorem pole_source_tangents (Y : Generator 1) (δ h : ℝ) (x : P) :
    let s:=properOrbitReading Y (poleSourceSection δ h) x
    s.tangent 0 x=Real.exp (x 0) • tubeRadialUnit (x 1) ∧
    s.tangent 1 x=Real.exp (x 0) • tubeAngularUnit (x 1) := by
  intro s
  have d:=sliceMap.hasFDerivAt.comp x (Ericksen.Phase.planar_deriv 1 0 x).1.hasFDerivAt
  have read (i : Fin 2) : s.tangent i x=Real.exp (x 0) • sliceMap (planarColumn 1 0 x i):=by
    change fderiv ℝ (sliceMap ∘ planar 1 0) x _=_
    rw [d.fderiv,ContinuousLinearMap.comp_apply,←map_smul,←(Ericksen.Phase.planar_deriv 1 0 x).2]
    rfl
  constructor
  · rw [read];congr 1;ext i;fin_cases i <;> simp [planarColumn,sliceMap,tubeRadialUnit,cyl,basisVector]
  · rw [read];congr 1;ext i;fin_cases i <;> simp [planarColumn,sliceMap,tubeAngularUnit,basisVector]

/-- The finite phase velocity in the posed ruler has its actual signed height
and both of its spin-dependent transverse entries. -/
theorem pole_source_velocity (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0) (δ h : ℝ) (x : P) :
    let s:=properOrbitReading (polarRulerGenerator Y U) (poleSourceSection δ h) x
    let r:=Real.exp (x 0)
    s.velocity x=![δ*r*(Real.cos (x 1)-ω*Real.sin (x 1)),δ*r*(Real.sin (x 1)+ω*Real.cos (x 1)),h] := by
  intro s r
  rw [show s.velocity x=_ from proper_reading_velocity _ _ _,pole_posed_velocity Y U ort det ω spin cen]
  ext i;fin_cases i <;> simp [poleSourceSection,sliceMap,planar,r] <;> ring

/-- The physical source speed, signed density, tangent Gram and mixed entries
in one formula on every finite log-disk. At the southern pole the signed
density is negative. -/
theorem pole_source_readings (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0) (δ h : ℝ) (x : P) :
    let s:=properOrbitReading (polarRulerGenerator Y U) (poleSourceSection δ h) x
    let r:=Real.exp (x 0)
    s.speed x=h^2+(δ*r)^2*(1+ω^2) ∧ s.density x=h*r^2 ∧
      s.mixed 0 x=δ*r^2 ∧ s.mixed 1 x=δ*ω*r^2 ∧
      dot (s.tangent 0 x) (s.tangent 0 x)=r^2 ∧ dot (s.tangent 0 x) (s.tangent 1 x)=0 ∧
      dot (s.tangent 1 x) (s.tangent 1 x)=r^2 := by
  intro s r
  have v:=pole_source_velocity Y U ort det ω spin cen δ h x
  have T:=pole_source_tangents (polarRulerGenerator Y U) δ h x
  change s.velocity x= _ at v
  change s.tangent 0 x=_ ∧ s.tangent 1 x=_ at T
  have trig:=Real.sin_sq_add_cos_sq (x 1)
  simp only [OrbitSection.speed,OrbitSection.density,OrbitSection.mixed,v,T.1,T.2]
  simp [dot,crossProduct,tubeRadialUnit,tubeAngularUnit,cyl,Fin.sum_univ_three,←show Real.exp (x 0)=r from rfl]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (δ*r)^2*(1+ω^2)*trig
  · left;linear_combination r^2*trig
  · linear_combination δ*r^2*trig
  · linear_combination δ*ω*r^2*trig
  · linear_combination r^2*trig
  · ring
  · linear_combination r^2*trig

/-- Every finite order of the actual section position is bounded uniformly
on each finite coordinate ball, independently of the scales and heights. -/
theorem pole_source_position_jets (δ h : ℕ→ℝ) (p : P) (R : ℝ) (k : ℕ) :
    UniformJets k (ball p R) (fun n=>(poleSourceSection (δ n) (h n)).position) := by
  have val : UniformValues (ball p R) (fun (_ : ℕ) (x : P)=>x):=by
    refine ⟨‖p‖+|R|,by positivity,?_⟩;intro n x hx
    have b:=norm_add_le (x-p) p
    rw [sub_add_cancel] at b
    rw [mem_ball,dist_eq_norm] at hx
    linarith [le_abs_self R]
  exact jets_of_bounded_state isOpen_ball val (fun _ _ _=>contDiffAt_id)
    (fun _=>ContinuousLinearMap.id ℝ P) contDiff_const (fun _ x _=>hasFDerivAt_id x)
    k _ (sliceMap.contDiff.comp (Ericksen.Plane.planar_smooth 1 0))

end
end Ericksen.Plane.Dilation
