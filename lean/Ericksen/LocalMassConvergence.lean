import Ericksen.BallVariance

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
noncomputable section

/-- Almost-everywhere convergence of nonnegative integrable densities of
the same total mass gives convergence of their mass on every measurable
set, including sets whose boundary has positive measure. -/
theorem set_mass_tendsto_of_total_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (fi : ∀ n, Integrable (f n) μ) (gi : Integrable g μ)
    (fn : ∀ n x, 0 ≤ f n x) (gn : ∀ x, 0 ≤ g x)
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (mass : ∀ n, ∫ x, f n x ∂μ = ∫ x, g x ∂μ) {B : Set α} (mB : MeasurableSet B) :
    Tendsto (fun n => ∫ x in B, f n x ∂μ) atTop (𝓝 (∫ x in B, g x ∂μ)) := by
  let q := fun n x => min (f n x) (g x)
  have qm (n : ℕ) : AEStronglyMeasurable (q n) μ :=
    (continuous_min.comp_aestronglyMeasurable₂ (fi n).aestronglyMeasurable gi.aestronglyMeasurable)
  have bd (n : ℕ) (x : α) : ‖q n x‖ ≤ g x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (fn n x) (gn x))]
    exact min_le_right _ _
  have qi (n : ℕ) : Integrable (q n) μ := gi.mono' (qm n) (Eventually.of_forall (bd n))
  have lim (s : Set α) : Tendsto (fun n => ∫ x in s, q n x ∂μ) atTop (𝓝 (∫ x in s, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence g (fun n => (qm n).restrict)
      gi.integrableOn (fun n => Eventually.of_forall (bd n))
    filter_upwards [ae_restrict_of_ae (s := s) conv] with x hx
    simpa [q] using hx.min (tendsto_const_nhds (x := g x))
  have cmp (s : Set α) (n : ℕ) : (∫ x in s, q n x ∂μ) ≤ ∫ x in s, f n x ∂μ :=
    integral_mono (qi n).integrableOn (fi n).integrableOn (fun _ => min_le_left _ _)
  have split := integral_add_compl mB gi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (lim B)
    (show Tendsto (fun n => (∫ x, g x ∂μ)-(∫ x in Bᶜ, q n x ∂μ)) atTop (𝓝 (∫ x in B, g x ∂μ)) by
      simpa only [← split,add_sub_cancel_right] using (tendsto_const_nhds (x := ∫ x, g x ∂μ)).sub (lim Bᶜ)) (cmp B)
  intro n
  change (∫ x in B, f n x ∂μ) ≤ (∫ x, g x ∂μ)-(∫ x in Bᶜ, q n x ∂μ)
  linarith only [integral_add_compl mB (fi n),cmp Bᶜ n,mass n]

end
end Ericksen.Plane.RadialLift
