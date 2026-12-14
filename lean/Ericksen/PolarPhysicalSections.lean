import Ericksen.PolarPairedReadings
import Ericksen.PolarGermPressureRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The two centers, oriented source ruler, spin axis and physical shell
germs of the developed chart. Recorded here for the finite equations. -/
structure PoleMatchedDevelopment {d c q U spinRate S} (_g : DevelopedPolarFamily d c q U spinRate S) : Prop where
  source : c.sourceCenter=0
  target : c.spatial.field q=0
  ort : U.transpose*U=1
  det : U.det=1
  spin : c.material.spin=spinRate • U.mulVec (basisVector 2)
  physical : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)

/-- The density of both coherent sections is exactly signed height times
squared log-coordinate radius, at every positive scale. -/
theorem pole_paired_densities {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (P : PoleMatchedDevelopment g) {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) (x : Phase.P) :
    let a:=properOrbitReading (polarRulerGenerator c.material U) (poleSourceSection δ h) x
    let b:=properOrbitReading c.spatial (polePairedSlice g δ h k o) x
    a.density x=h*(Real.exp (x 0))^2 ∧ b.density x=h*(Real.exp (x 0))^2 := by
  obtain ⟨v,j⟩:=pole_paired_slice_columns g pd h k o x
  obtain ⟨_,eq,_⟩:=pole_section_columns_readings _ _ x v j
  exact ⟨(pole_source_readings _ _ P.ort P.det _ P.spin (P.source ▸ c.source_zero) δ h x).2.1,
    eq.trans (pole_target_point_readings g P.source P.target P.ort P.det P.spin P.physical pd h k x).1⟩

/-- On a horizontal slice of nonzero signed height both pressure rows hold
pointwise for a single pair of slopes from the original developed chart. -/
theorem pole_physical_pressure_rows {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (P : PoleMatchedDevelopment g) {δ : ℝ} (pd : 0<δ) {h : ℝ} (nh : h≠0) (k : ℤ) (o : V) (x : Phase.P) :
    let Y:=polarRulerGenerator c.material U
    let a:=materialSlopePair (g.frame 0) Y c.spatial
    let s:=poleSourceSection δ h
    let t:=polePairedSlice g δ h k o
    properPlanarRow s t Y c.spatial δ a.1 (diagonal d).trace x ∧
      properPlanarRow t s c.spatial Y δ a.2 (diagonal d).adjugate.trace x := by
  intro Y a s t
  let z:=poleZoomLabel δ h k (sliceMap x)
  let f:=g.frame z
  have point : physicalPoint s x=f.chart.base.coords:=(pole_source_restores pd h k x).trans (g.mark _).symm
  have target : physicalPoint t x=f.point:=pole_paired_restores g pd.ne' h k o x
  have src (y : Phase.P) : ContDiffAt ℝ 2 s.position y:=
    (pole_source_position_jets (fun _=>δ) (fun _=>h) y 1 2).regular 0 y (mem_ball_self one_pos)
  apply pole_paired_rows_at f s t Y c.spatial a x rfl pd.ne' _ point target
  · exact ((pole_placed_slice_germ g pd h k x).symm).trans (.of_forall fun y=>(pole_paired_restores g pd.ne' h k o y).symm)
  · exact pole_developed_pressure_data g Y c.spatial (developed_frame_match g P.source P.target P.ort P.det P.spin P.physical) z
  · apply Filter.Eventually.of_forall;intro y
    obtain ⟨src,tgt⟩:=pole_paired_densities g P pd h k o y
    rw [src,tgt];exact ⟨mul_ne_zero nh (pow_ne_zero _ (Real.exp_pos _).ne'),mul_ne_zero nh (pow_ne_zero _ (Real.exp_pos _).ne')⟩
  · exact fun y=>⟨src y,((pole_paired_slice_smooth g pd h k o).contDiffAt.of_le (by decide))⟩

end
end Ericksen.Plane.Dilation
