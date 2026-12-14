import Ericksen.PolarPairedPressureSources

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Local pressure balance identifies the divergence of the physical
force with the pressure Laplacian at the mark. -/
theorem balanced_double_divergence (T : V → Mat) (p : V → ℝ) {x : V}
    (bal : pressureBalances T p x) : vectorDiv (divergence T) x = shearLaplacian p x := by
  apply Finset.sum_congr rfl; intro i _
  have eq : (fun z => divergence T z i) =ᶠ[𝓝 x] partialD i p := bal.mono fun _ h => h.2 i
  exact DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) _

/-- Incompressibility supplies the two pressure witnesses. Consequently
the stresses themselves obey (1) in double-divergence form, even when the
pressures are defined only on separate local neighborhoods. -/
theorem paired_stress_twist_sources {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) :
    let x := f.chart.base.coords
    let h := fun j => directorHelicity (poleDirector f j) x
    vectorDiv (divergence (fun z => (pullMetric (placed f.chart) z).adjugate)) x = poleTwistSource d 1 h ∧
    vectorDiv (divergence (spatialB f.chart)) f.point = poleTwistSource d d h := by
  obtain ⟨_, pm, _, hm⟩ := paired_material_gram_pressures f.chart f.inc
  obtain ⟨pp, _, hp, _⟩ := Spectrum.linear_pressures f.chart f.inc
  have pair := physical_paired_twist_pressure_sources pos inj f pm pp hm hp
  exact ⟨(balanced_double_divergence _ _ hm).trans pair.1, (balanced_double_divergence _ _ hp).trans pair.2⟩

/-- A single finite constant bounds both physical double divergences
over all lifted longitudes on a unit-shell subcap of the isolated label. -/
theorem pole_uniform_double_divergence {d c q U spinRate S e s δ B i}
    (pos : ∀ i, 0 < d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z : poleSide e, poleSideRadius z ≤ t →
      let f := g.frame (poleUnitLabel z.val)
      |vectorDiv (divergence (fun y => (pullMetric (placed f.chart) y).adjugate)) f.chart.base.coords| ≤ K ∧
      |vectorDiv (divergence (spatialB f.chart)) f.point| ≤ K := by
  obtain ⟨t, pt, ts, _, K, _, pk, bound⟩ := pole_twist_control pos inj g H E L
  refine ⟨t, pt, ts, K, pk, ?_⟩
  intro z small f
  have b := (bound z small).2
  rw [←g.mark (poleUnitLabel z.val)] at b
  have pair := paired_stress_twist_sources f pos inj
  exact ⟨pair.1 ▸ b.1, pair.2 ▸ b.2⟩

end
end Ericksen.Plane.Dilation
