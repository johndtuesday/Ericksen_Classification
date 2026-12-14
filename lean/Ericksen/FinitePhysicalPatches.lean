import Ericksen.PhysicalInverseBall
import Ericksen.FiniteSpectralRoots

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix OrbitPair

/-- Shrink the marked label disk once so that all its target displacements
lie in a prescribed neighborhood of zero, retaining closed-disk convergence
and every finite order of uniform jet bounds on the smaller disk. -/
theorem slice_disk_in {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : MarkedCylinder a.frame.chart) {U : Set V} (around : U∈𝓝 0) :
    ∃ D : SliceDisk q m,∀ z∈closedBall m.label D.radius,m.targetOffset z∈U := by
  obtain ⟨D⟩:=slice_disk_exists q pos inj nz a m
  have lim : Tendsto m.targetOffset (𝓝 m.label) (𝓝 0) := by
    simpa only [m.offsets_at_label.2] using (m.offsets_smooth.2.continuous.continuousAt (x:=m.label)).tendsto
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp (lim.eventually around)
  let ρ:=min D.radius (r/2)
  have p : 0<ρ:=lt_min D.positive (half_pos pr)
  have small : closedBall m.label ρ⊆closedBall m.label D.radius:=closedBall_subset_closedBall (min_le_left _ _)
  have inside :=fun z (hz : z∈closedBall m.label ρ) => D.inside z (small hz)
  refine ⟨⟨ρ,p,inside,D.material.mono small,D.spatial.mono small,
    fun k => finite_slice_jets q pos inj nz m (fun z hz => inside z (ball_subset_closedBall hz)) k⟩,?_⟩
  exact fun _ hz => sub (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self pr)) hz)

/-- The measured finite sections are realized on a single positive label
disk by connected analytic physical charts which agree with the original
marked placements in both directions. Every patch has incompressible
equilibrium, the original generator law and the squared axial spectral germ. -/
theorem finite_physical_patches {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : AlignedCylinder a.frame.chart q.u q.v)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) :
    ∃ D : SliceDisk q m.toMarkedCylinder,∀ n,
      ∃ p : DevelopedPatch (ball m.label D.radius) (sourceOrbitSlice q m.toMarkedCylinder n)
        (targetOrbitSlice q m.toMarkedCylinder n) (m.E^2),ChartAgreement p.chart (g (q.index n)).chart := by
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
    fun z hz => (matchSection _ (inside z (ball_subset_closedBall hz))).2,agree.push s t (push _),spec⟩,agree⟩

end
end Ericksen.Plane
