import Ericksen.MarkedRadialJet

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The unscaled material strain, compared at corresponding small Cartesian
displacements at the two radii on the marked ray. Only germs are compared. -/
def radialStrainAgreement {d : V} (f : BasedFrame d) (s : Generator 0) (y : P) : Prop :=
  ∀ᶠ r : ℝ in 𝓝 (y 0),∀ᶠ w : V in 𝓝 0,
    pullMetric (placed f.chart) (sourceMeridianSlice f s y ![r,y 1]+r • w)=
      pullMetric (placed f.chart) (f.chart.base.coords+y 0 • w)

/-- The fixed radial, tangential and signed axial Cartesian directions agree
at every compatible rebase on the same meridian of a pure rotation. -/
theorem meridian_ruler_rebase {d : V} (f g : BasedFrame d) (s : Generator 0) {y q : P}
    (hy : y 0≠0) (hq : q 0≠0) (ns : dot s.spin s.spin≠0) (pure : dot s.spin s.translation=0)
    (mark : g.chart.base.coords=sourceMeridianSlice f s y q)
    (orient : signedRulerVolume (radiusRulers g (q 0) 0).2.2.1=signedRulerVolume (radiusRulers f (y 0) 0).2.2.1) :
    physicalDirections g s (q 0)=physicalDirections f s (y 0) := by
  have vel : (q 0)⁻¹ • s.field g.chart.base.coords=(y 0)⁻¹ • s.field f.chart.base.coords := by
    rw [mark,slice_pure_velocity f s y q hy ns pure,smul_smul]
    congr 1; field_simp
  simp only [physicalDirections,sourceMeridianDirection,orient,vel]

/-- Equal germs of actual Cartesian strain have identical measured third jets. -/
theorem measured_third_jet_congr {A B : V → RulerColumns} {x : V} (eq : A =ᶠ[𝓝 x] B) :
    measuredThirdJet A x=measuredThirdJet B x :=
  (extend_congr (fun i (_ : V) => basisVector i)
    (extend_congr (fun i (_ : V) => basisVector i) (extend_congr (fun i (_ : V) => basisVector i) eq))).self_of_nhds

/-- On the actual canonical radial ray the finite observation is the third
jet of the original material metric, sampled in a single fixed Cartesian ruler. -/
theorem marked_radial_jet_physical {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) :
    let D : Mat := physicalDirections f s (y 0)
    ∀ᶠ r : ℝ in 𝓝 (y 0),markedRadialJet f s t y r=
      measuredThirdJet (rulerStress (pullMetric (placed f.chart)) (sourceMeridianSlice f s y ![r,y 1]) r D) 0 := by
  intro D
  obtain ⟨g,_,_,_,reb⟩ := local_meridian_chart_family f s t y
  have ct : Tendsto (sourceMeridianSlice f s y) (𝓝 y) (𝓝 f.chart.base.coords) :=
    source_meridian_slice_mark f s y ▸ (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  have pr : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have pair : (![y 0,y 1] : P)=y := by ext i; fin_cases i <;> rfl
  have line : Continuous (fun r : ℝ => (![r,y 1] : P)) := continuous_pi fun i => by
    fin_cases i; exact continuous_id; exact continuous_const
  apply (line.tendsto' _ _ pair).eventually
    (p:=fun q => readCartesianState d (dot s.spin s.spin) (markedMeridianState f s t y q)=
      measuredThirdJet (rulerStress (pullMetric (placed f.chart)) (sourceMeridianSlice f s y q) (q 0) D) 0)
  filter_upwards [pr,reb,orientation_of_rebases f g s y hy pos inj reb,
    ct.eventually (eventually_eventually_nhds.mpr push)] with q hq rb orient motion
  obtain ⟨_,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=sourceMeridianSlice f s y q := by rw [chart]; rfl
  have ns : dot s.spin s.spin≠0 := fun h => ss (dotProduct_self_eq_zero.mp h)
  have same := marked_meridian_rebase f (g q) s t hy.ne' hq.ne' ns chart axes orient
  have dirs := meridian_ruler_rebase f (g q) s hy.ne' hq.ne' ns pure mark orient
  have matchQ : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact motion
  rw [←same,marked_meridian_value,physical_cartesian_reading _ s t hq ss pure pos inj matchQ (by rw [mark]; exact marked_source_speed f s y hy ss pure radius q),dirs]
  have h := placement_stress_germ (g q) hq.ne' D
  have jet := (extend_congr (fun i (_ : V) => basisVector i)
    (extend_congr (fun i (_ : V) => basisVector i) (extend_congr (fun i (_ : V) => basisVector i) h))).self_of_nhds
  rw [show placed (g q).chart=placed f.chart by rw [chart]; rfl,mark] at jet
  exact jet

/-- Scale agreement of the original Cartesian strain gives equality of all
normalized jet readings along the marked radial ray. -/
theorem constant_jet_of_radial_strain {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin)
    (strain : radialStrainAgreement f s y) :
    markedRadialJet f s t y =ᶠ[𝓝 (y 0)] fun _ => markedRadialJet f s t y (y 0) := by
  let D : Mat := physicalDirections f s (y 0)
  have phys := marked_radial_jet_physical f s t y hy ss pure pos inj push radius
  have pair : (![y 0,y 1] : P)=y := by ext i; fin_cases i <;> rfl
  have base := phys.self_of_nhds
  rw [pair,source_meridian_slice_mark] at base
  filter_upwards [phys,strain] with r read eq
  rw [read,base]
  have coord := (Cartesian.linear D.transpose).continuous.tendsto' 0 0 (map_zero _)
  have same : rulerStress (pullMetric (placed f.chart)) (sourceMeridianSlice f s y ![r,y 1]) r D =ᶠ[𝓝 0]
      rulerStress (pullMetric (placed f.chart)) f.chart.base.coords (y 0) D := by
    filter_upwards [coord.eventually eq] with z hz
    exact congrArg (BlockStress.conjugate D) hz
  exact measured_third_jet_congr same

end
end Ericksen.Plane.CylinderModes
