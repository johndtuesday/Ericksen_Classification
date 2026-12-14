import Ericksen.MovingCylinderSections

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- The same connected real analytic disk carries a physical patch for every finite pair with its own screw translations. -/
theorem moving_physical_patches {d box g} {s t : MovingMotion} (q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : AlignedCylinder a.frame.chart q.u q.v)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x ((s.motion n).field x)=
      (t.motion n).field (placed (g n).chart x)) :
    ∃ D : SliceDisk q m.toMarkedCylinder,∀ n,
      ∃ p : DevelopedPatch (ball m.label D.radius) (movingSourceSlice q m.toMarkedCylinder n)
        (movingTargetSlice q m.toMarkedCylinder n) (m.E^2),ChartAgreement p.chart (g (q.index n)).chart := by
  obtain ⟨R,pR,sub,charts⟩:=finite_inverse_ball q pos inj nz
  obtain ⟨D,inside⟩:=slice_disk_in q pos inj nz a m.toMarkedCylinder (ball_mem_nhds 0 pR)
  obtain ⟨i,ax⟩:=aligned_axial_index q pos inj nz m
  refine ⟨D,?_⟩
  intro n
  let f:=g (q.index n)
  obtain ⟨e,co,dom⟩:=charts n
  obtain ⟨c,agree,conn,ana,matchSection⟩:=restore_finite_chart (q.extension n) pos inj (nz _) pR sub e co dom
  have spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y-m.E^2 • (1:Mat)).det=0 := by
    rw [agree.point,←ax]
    filter_upwards [agree.strain,based_frame_root f i] with y same root
    rw [same]; exact root
  refine ⟨⟨c,agree.equilibrium f.inc,c.source,c.openSource,conn,Subset.rfl,c.hasBase,ana,
    fun z hz => (matchSection _ (inside z (ball_subset_closedBall hz))).1,
    fun z hz => (matchSection _ (inside z (ball_subset_closedBall hz))).2,agree.push (s.motion _) (t.motion _) (push _),spec⟩,agree⟩

end
end Ericksen.Plane.ScrewExterior
