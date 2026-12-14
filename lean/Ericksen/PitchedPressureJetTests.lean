import Ericksen.PitchedPressureArm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
open scoped ContDiff

/-- The physical Cartesian third jet of the pitched state is the actual
jet of the normalized placement in the orthonormal drift-free ruler. -/
theorem pitched_placement_third_jet {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {c : V} (axis : s.rotation (s.field c)=0)
    {r : ℝ} (pr : 0<r) (rad : orbitRadiusSq s c f.chart.base.coords=r^2) :
    screwCartesianJet d (dot s.spin s.spin) 1 (screwStateMark f s t r)=
      measuredThirdJet (placementStrain (cartesianPlacement f r (screwBasis s (screwTangentialVelocity s f.chart.base.coords r)))) 0 := by
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  have ort := (gram_unit_matrix _).mpr (physical_screw_basis_proper s ss axis pr rad).1
  have law := screw_material_initial_at_mark f pos inj s t ss push pr
  rw [physical_material_orientation f pos inj pr] at law
  simpa only [Function.comp_apply,cartesian_placement_zero,law,screwCartesianJet,D] using
    (physical_third_jet_germ f pr pos inj D ort).self_of_nhds.symm

/-- The longitudinal equations include the axial pitch term and its
ordered Cartesian derivatives. Pressure closedness uses the same actual
Cartesian strain jet. -/
def pitchedPressureRow (G p : ℝ) : PressureTest → StrainThree → ℝ
  | .slope b,j => pitchedMovingSlope G p b (0,j.1.1)
  | .slopeD b i,j => offsetPartial (pitchedMovingSlope G p b) i (0,j.1)
  | .slopeDD b i k,j => offsetPartial (offsetPartial (pitchedMovingSlope G p b) i) k (0,j)
  | .curl i j,T => curlReading i j T.1
  | .curlD i j a,T => jetPartial (curlReading i j) a T

/-- Both fixed slopes, their first and second ordered Cartesian
derivatives, the transverse curl, and its first derivatives hold on the
actual pitch-varying locus, with the pitch measured on the very same germ. -/
theorem actual_pitched_pressure_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (row : PressureTest) :
    pitchedPressureRow G (x (.inr 0)) row (screwCartesianJet d G 1 x)=pressureJetRhs k l row := by
  obtain ⟨f,s,t,c,r,hr,ss,_,hg,_,axis,rad,push,fs,bs,rfl⟩ := mem
  subst G; subst k; subst l
  let G := dot s.spin s.spin
  let p := screwSignedPitch s/r
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let C := placementStrain (cartesianPlacement f r D)
  let J := extendJet (fun a _=>basisVector a) C
  let T := extendJet (fun a _=>basisVector a) J
  have ort := mul_eq_one_comm.mp (physical_screw_basis_proper s ss axis hr rad).1
  have sm := normalized_gram_smooth f hr.ne' D
  have sm1 : ∀ᶠ z in 𝓝 (0:V),ContDiffAt ℝ ∞ J z := sm.mono fun _ h=>physical_extend_smooth h
  have sm2 := physical_extend_smooth sm1.self_of_nhds
  have slopes := pitched_measured_slope_germ f pos inj s t ss push axis hr rad
  obtain ⟨b,bal⟩ := normalized_forward_pressure f hr.ne' D ort
  have curls := balanced_curl_germ C b sm bal
  rw [pitched_placement_third_jet f pos inj s t ss push axis hr rad]
  cases row with
  | slope a => exact (slopes a).self_of_nhds
  | slopeD a i => exact (constant_offset_jets (pitchedMovingSlope G p a) J _ (pitched_moving_slope_analytic _ _ _) sm1 (slopes a) i i).1
  | slopeDD a i j => exact (constant_offset_jets (pitchedMovingSlope G p a) J _ (pitched_moving_slope_analytic _ _ _) sm1 (slopes a) i j).2
  | curl i j => exact (curls i j).self_of_nhds
  | curlD i j a =>
    change jetPartial (curlReading i j) a (extendJet _ T 0)=0
    rw [jet_partial_chain _ T _ (curl_reading_analytic _ _ _).differentiableAt (sm2.differentiableAt (by simp)),
      show fderiv ℝ (curlReading i j ∘ T) 0=fderiv ℝ (fun _ : V=>(0:ℝ)) 0 from (curls i j).fderiv_eq]; simp

end
end Ericksen.Plane.CylinderModes
