import Ericksen.ScrewRadialCubic

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- For a coherent band uniformly converging to an actual state, the
three-weight splitting on its ideal tangent suffices for exact exterior
height-independence of all physical entries. -/
theorem convergent_screw_band_stationary_tail {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {z : ℝ → ℝ → E₂₂} {o : E₂₂} (band : coherentScrewBand d G H k l z)
    (mem : o∈screwLocus d G H k l) (lim : uniformRadialLimit univ z o)
    (spectral : ∀ rf : screwStateField d G 0 o=0,radialSplit (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap) :
    ∀ᶠ r in atTop,∀ j : ℝ,z j r=z 0 r := by
  obtain ⟨rf,zf⟩ := coherent_screw_limit_stationary pos inj band lim
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  obtain ⟨reg,zero,der,_⟩ := pitched_chart_field_laws pos inj C 0 rf
  obtain ⟨F,Q,_,_,_,lift⟩ := analytic_split_trapped_chart _ reg zero A (ContinuousLinearMap.ext der) (spectral rf)
  obtain ⟨hm,hr,ha⟩ := coherent_screw_band_equations pos inj band
  obtain ⟨pv,pr⟩ := uniform_actual_projection (K:=univ) C lim (hm.mono fun r h j _=>h j) (hr.mono fun r h j _=>h j)
  have back := pr.mono fun r h j hj=>(h j hj).1
  have az := uniform_actual_axial_equation C back ha
  obtain ⟨rz,at0,_,_⟩ := pitched_chart_field_laws pos inj C 1 zf
  obtain ⟨a,b,tail⟩ := whole_line_stationary_exterior Q lift pv (pr.mono fun r h j=>(h j (mem_univ _)).2) az rz.contDiffAt at0
  filter_upwards [back,tail] with r h ray
  intro j
  rw [h j (mem_univ _),h 0 (mem_univ _),ray j,ray 0]

/-- The canonical measured band need only converge to an actual fixed-data
mark and pass the three-weight tangent test there to classify the starting chart. -/
theorem cylinder_of_convergent_based_band {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (m : PhysicalMeridian s c f.chart.base.coords) (motion : forwardMatch f s t) {z} (band : basedScrewBand f s t m z)
    (o : E₂₂) (mem : o∈screwLocus d (dot s.spin s.spin) (dot t.spin t.spin)
      (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point))
    (lim : uniformRadialLimit univ z o)
    (spectral : ∀ rf : screwStateField d (dot s.spin s.spin) 0 o=0,radialSplit (pitchedOperator pos inj
      (dot s.spin s.spin) (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords)
      (forceSlope (inverseCoord f.chart) t f.point) o 0 rf).toContinuousLinearMap) : Nonempty (MarkedCylinder f.chart) := by
  obtain ⟨r,pr,all⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (convergent_screw_band_stationary_tail pos inj (based_screw_band_coherent band ss ts axis) mem lim spectral)).exists
  exact based_cylinder_of_axial_zero f pos inj s t ss axis m motion band
    ((based_height_independent_iff_axial_zero band pos inj).mp (based_height_independent_of_slice band pos inj pr all))

end
end Ericksen.Plane.CylinderModes
