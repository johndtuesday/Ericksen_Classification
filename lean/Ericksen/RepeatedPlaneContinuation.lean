import Ericksen.RepeatedProjector
import Ericksen.PhysicalChartDomain
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
noncomputable section

/-- An eigenvector in a seed neighborhood remains an eigenvector with the same
eigenvalue on the entire connected chart of an entrywise real analytic strain. -/
theorem repeated_plane_continuation {U : Set V} {A : V → Mat} {a : V} (v : V) (m : ℝ)
    (connected : IsPreconnected U) (seed : a ∈ U)
    (analytic : ∀ i j, AnalyticOnNhd ℝ (fun y => A y i j) U)
    (germ : ∀ᶠ y in 𝓝 a, (A y).mulVec v = m • v) :
    ∀ y ∈ U, (A y).mulVec v = m • v := by
  intro y hy; ext i
  have reg : AnalyticOnNhd ℝ (fun z => (A z).mulVec v i) U :=
    fun z hz => Finset.univ.analyticAt_sum fun j _ => (analytic i j z hz).mul analyticAt_const
  exact reg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (m • v) i))
    connected seed (germ.mono fun z h => congrFun h i) hy

/-- Analyticity of the placement at the inverse images of the tested points makes
the entries of the actual spatial left Cauchy–Green tensor analytic. -/
theorem spatial_strain_analytic (c : Chart) {U : Set V} (sub : U ⊆ c.target)
    (forward : ∀ y ∈ U, AnalyticAt ℝ (placed c) (inverseCoord c y)) (i j : Fin 3) :
    AnalyticOnNhd ℝ (fun y => spatialB c y i j) U := by
  intro y hy
  let X := (c.inverse ⟨y⟩).coords
  have hx : X ∈ c.source := c.inverseMapsTo y (sub hy)
  have inv := chart_image_analytic c (singleton_subset_iff.mpr hx)
    (show AnalyticOnNhd ℝ (placed c) {X} by rintro x (rfl : x = X); exact forward y hy)
    y ⟨X, rfl, congrArg Current.coords (c.rightInv y (sub hy))⟩
  have d := (forward y hy).fderiv
  have entry (q k : Fin 3) : AnalyticAt ℝ (fun z => gradient c.place (c.inverse ⟨z⟩).coords q k) y := by
    let ev := ContinuousLinearMap.apply ℝ V (basisVector k)
    exact ((ContinuousLinearMap.proj q : V →L[ℝ] ℝ).analyticAt _).comp
      ((ev.analyticAt _).comp (d.comp inv))
  exact Finset.univ.analyticAt_sum fun k _ => (entry i k).mul (entry j k)

/-- On an inverse-function neighborhood, one fixed unit vector in the repeated
plane of an open seed supplies the current-development conclusion at the base,
including a base point where the rank changes. -/
theorem current_repeated_plane_at_base (c : Chart) {U : Set V} {a : V} {m s : ℝ}
    (distinct : m ≠ s) (sub : U ⊆ c.target) (connected : IsPreconnected U)
    (base : U ∈ 𝓝 (c.place c.base).coords) (seed : a ∈ U)
    (forward : ∀ y ∈ U, AnalyticAt ℝ (placed c) (inverseCoord c y))
    (localLine : ∃ v : V, dot v v = 1 ∧ ∀ᶠ y in 𝓝 a,
      (simpleLineProjector m s (spatialB c y)).mulVec v = 0) :
    ∃ v : V, dot v v = 1 ∧ ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).mulVec v = m • v := by
  obtain ⟨v, unit, germ⟩ := localLine
  have all := repeated_plane_continuation v m connected seed (spatial_strain_analytic c sub forward)
    (germ.mono fun y h => (projector_kernel_iff m s distinct _ _).mp h)
  exact ⟨v, unit, Filter.mem_of_superset base all⟩

end
end Ericksen.Repeated
