import Ericksen.PitchedBasedBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The three rows of the fixed material cylindrical ruler on a source
meridian, in radial, circumferential and axial order. -/
def meridianScrewRuler {s : Generator 0} {c x : V} (m : PhysicalMeridian s c x) : Mat :=
  ![m.basis (basisVector 0),crossProduct (m.basis (basisVector 1)) (m.basis (basisVector 0)),m.basis (basisVector 1)]

/-- Along the entire positive source meridian the drift-corrected cylindrical
ruler is independent of both radius and height, including for a pitched screw. -/
theorem physical_screw_basis_on_meridian (s : Generator 0) (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) {r : ℝ} (pr : 0<r) (j : ℝ) :
    screwBasis s (screwTangentialVelocity s (m.atCoord r j) r)=meridianScrewRuler m := by
  let B : Mat := screwBasis s (screwTangentialVelocity s (m.atCoord r j) r)
  obtain ⟨_,rad,_,ax⟩ := screw_physical_directions s ss (x:=m.atCoord r j) axis pr
  change r • B 0=_ at rad
  rw [PhysicalMeridian.atCoord,m.projection] at rad
  have r0 := (smul_right_injective _ pr.ne') rad
  have r2 : B 2=m.basis (basisVector 1) := ax.trans m.axial
  have orth := (physical_screw_orthonormal s ss axis pr (m.coordinate_readings pr j).2).1
  have volume : signedRulerVolume B=1 := by
    unfold signedRulerVolume; rw [screw_basis_cross_orientation s ss _]
    simpa using orth 0 0
  have mid := (unit_ruler_cross_axes B orth).2.1
  rw [volume,one_smul,r2,r0] at mid
  change B=_
  funext i; fin_cases i
  · exact r0
  · exact mid.symm
  · exact r2

/-- In a neighborhood on the physical material meridian, all nine Cartesian
Gram entries of this one placement are recovered from its measured states
by a fixed change of orthonormal basis. -/
theorem screw_meridian_cartesian_strain {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch h s t)
    {c x : V} (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (y : P) (py : 0<y 0)
    (point : h.chart.base.coords=m.atCoord (y 0) (y 1)) :
    ∀ᶠ q in 𝓝 y,pullMetric (placed h.chart) (m.atCoord (q 0) (q 1))=
      (meridianScrewRuler m).transpose*screwTensorReading d (dot s.spin s.spin) 1 (measuredScrewGerm h s t y q)*meridianScrewRuler m := by
  let at_ := fun q : P=>m.atCoord (q 0) (q 1)
  have ct : Continuous at_ := by unfold at_ PhysicalMeridian.atCoord; fun_prop
  have near : Tendsto at_ (𝓝 y) (𝓝 h.chart.base.coords) := by rw [point]; exact ct.continuousAt.tendsto
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds py
  filter_upwards [positive,near.eventually (based_meridian_rebase h),
    near.eventually (eventually_eventually_nhds.mpr push)] with q pq rb motion
  obtain ⟨hx,b,chart,axes⟩ := rb
  have mark : b.chart.base.coords=at_ q := by rw [chart]; rfl
  have match_ : forwardMatch b s t := by unfold forwardMatch; rw [chart]; exact motion
  have rad : orbitRadiusSq s c b.chart.base.coords=(q 0)^2 := mark ▸ (m.coordinate_readings pq (q 1)).2
  have gram := screw_state_cartesian_gram b s t pq pos inj ss match_ axis rad
  have value : screwStateMark b s t (q 0)=measuredScrewGerm h s t y q := by
    rw [screw_source_reading_slice h pos inj s t ss axis m y py point,←screw_source_reading_mark b]
    unfold screwSourceReading chartMeridianState chartMeridianVelocity
    rw [chart,axes]; rfl
  rw [physical_material_orientation b pos inj pq,value,mark] at gram
  change pullMetric (placed b.chart) (at_ q)=_ at gram
  rw [show screwBasis s (screwTangentialVelocity s (at_ q) (q 0))=meridianScrewRuler m from
    physical_screw_basis_on_meridian s ss axis m pq _] at gram
  rw [chart] at gram
  exact gram

/-- At every positive label a representative for the based band reads its
entire Cartesian strain on an open two-dimensional meridian neighborhood. -/
theorem based_band_meridian_strain {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0)
    (y : P) (py : 0<y 0) :
    ∃ h : BasedFrame d,h.chart.base.coords=m.atCoord (y 0) (y 1) ∧ forwardMatch h s t ∧
      ∀ᶠ q in 𝓝 y,pullMetric (placed h.chart) (m.atCoord (q 0) (q 1))=
        (meridianScrewRuler m).transpose*screwTensorReading d (dot s.spin s.spin) 1 (z (q 1) (q 0))*meridianScrewRuler m := by
  obtain ⟨h,mark,pm,_,_,eq⟩ := band.2 y py
  refine ⟨h,mark,pm,?_⟩
  filter_upwards [eq,screw_meridian_cartesian_strain h pos inj s t ss pm axis m y py mark] with q hz law
  exact hz ▸ law

end
end Ericksen.Plane.CylinderModes
