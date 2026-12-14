import Ericksen.FrameChartJacobian
import Mathlib.MeasureTheory.Function.Jacobian

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Function

/-- Lebesgue area of a measurable coordinate cell, with the absolute
density of the ordered radial–axial frame. -/
def chartFrameMass (A : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane) (S : Set OrbitPlane) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal (chartFrameDensity (A x))

/-- The pointwise Jacobian identity integrates on a measurable, injective
chart piece. Within-derivatives suffice, including on its boundary. -/
theorem chart_mass_image (A B : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane) (S : Set OrbitPlane)
    (f : OrbitPlane → OrbitPlane) (D : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (hs : MeasurableSet S) (df : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x)
    (inj : InjOn f S) (c : ℝ) (hc : 0 ≤ c)
    (jac : ∀ x ∈ S, |(D x).det| * chartFrameDensity (B (f x)) = c * chartFrameDensity (A x)) :
    chartFrameMass B (f '' S) = ENNReal.ofReal c * chartFrameMass A S := by
  unfold chartFrameMass
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs df inj,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hs (ae_of_all _ ?_)
  intro x hx
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hc,jac x hx]

/-- A chart cell inside a compact region of continuous nondegenerate
frames has finite normalized area, including for an empty cell. -/
theorem chart_mass_finite (A : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (S C : Set OrbitPlane) (inside : S ⊆ C) (compact : IsCompact C)
    (cont : ContinuousOn A C) (reg : ∀ x ∈ C, (A x).det ≠ 0) : chartFrameMass A S < ⊤ := by
  rcases C.eq_empty_or_nonempty with empty|ne
  · simp [chartFrameMass,subset_empty_iff.mp (empty ▸ inside)]
  have density : ContinuousOn (fun x => chartFrameDensity (A x)) C :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn cont).abs).inv₀ (fun x hx => abs_ne_zero.mpr (reg x hx))
  obtain ⟨p,_,bound⟩ := compact.exists_isMaxOn ne density
  calc chartFrameMass A S ≤ ∫⁻ _ in S, ENNReal.ofReal (chartFrameDensity (A p)) :=
        setLIntegral_mono (μ:=volume) measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (bound (inside hx)))
       _ = ENNReal.ofReal (chartFrameDensity (A p)) * volume S := setLIntegral_const ..
       _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono inside).trans_lt compact.measure_lt_top)

/-- A positive-volume cell inside a compact nondegenerate chart has
strictly positive normalized area. -/
theorem chart_mass_positive (A : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (S C : Set OrbitPlane) (hs : MeasurableSet S) (pos : 0 < volume S)
    (inside : S ⊆ C) (compact : IsCompact C) (cont : ContinuousOn A C)
    (reg : ∀ x ∈ C, (A x).det ≠ 0) : 0 < chartFrameMass A S := by
  have ne : S.Nonempty := nonempty_of_measure_ne_zero pos.ne'
  have density : ContinuousOn (fun x => chartFrameDensity (A x)) C :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn cont).abs).inv₀ (fun x hx => abs_ne_zero.mpr (reg x hx))
  obtain ⟨p,hp,bound⟩ := compact.exists_isMinOn (ne.mono inside) density
  have low : 0 < ENNReal.ofReal (chartFrameDensity (A p)) := ENNReal.ofReal_pos.mpr
    (inv_pos.mpr (abs_pos.mpr (reg p hp)))
  calc 0 < ENNReal.ofReal (chartFrameDensity (A p)) * volume S := ENNReal.mul_pos low.ne' pos.ne'
       _ = ∫⁻ _ in S, ENNReal.ofReal (chartFrameDensity (A p)) := (setLIntegral_const ..).symm
       _ ≤ chartFrameMass A S := setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (bound (inside hx)))

/-- Double counting the source and image partitions of a finite atlas
forces its total normalized area to equal the scaling factor times itself. -/
theorem finite_chart_area_balance {ι : Type} [Fintype ι] (A : ι → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (S : ι → Set OrbitPlane) (U : ι → ι → Set OrbitPlane)
    (f : ι → ι → OrbitPlane → OrbitPlane) (D : ι → ι → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (hs : ∀ i j, MeasurableSet (U i j))
    (rows : ∀ i, (⋃ j, U i j) = S i ∧ Pairwise (Disjoint on U i))
    (cols : ∀ j, (⋃ i, f i j '' U i j) = S j ∧ Pairwise (Disjoint on (fun i => f i j '' U i j)))
    (df : ∀ i j x, x ∈ U i j → HasFDerivWithinAt (f i j) (D i j x) (U i j) x)
    (inj : ∀ i j, InjOn (f i j) (U i j)) (c : ℝ) (hc : 0 ≤ c)
    (jac : ∀ i j x, x ∈ U i j → |(D i j x).det| * chartFrameDensity (A j (f i j x)) =
      c * chartFrameDensity (A i x)) :
    (∑ i, chartFrameMass (A i) (S i)) = ENNReal.ofReal c * ∑ i, chartFrameMass (A i) (S i) := by
  have partition (B : OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane) (u : ι → Set OrbitPlane)
      (hu : ∀ i, MeasurableSet (u i)) (hd : Pairwise (Disjoint on u)) :
      chartFrameMass B (⋃ i, u i) = ∑ i, chartFrameMass B (u i) := by
    simp only [chartFrameMass,lintegral_iUnion hu hd,tsum_fintype]
  have imageMeas (i j) := measurable_image_of_fderivWithin (hs i j) (df i j) (inj i j)
  calc (∑ j, chartFrameMass (A j) (S j)) =
        ∑ j, ∑ i, chartFrameMass (A j) (f i j '' U i j) := by
          apply Finset.sum_congr rfl; intro j _
          rw [←(cols j).1]; exact partition _ _ (fun i => imageMeas i j) (cols j).2
       _ = ∑ i, ∑ j, chartFrameMass (A j) (f i j '' U i j) := Finset.sum_comm
       _ = ∑ i, ∑ j, ENNReal.ofReal c * chartFrameMass (A i) (U i j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact chart_mass_image _ _ _ _ _ (hs i j) (df i j) (inj i j) _ hc (jac i j)
       _ = ENNReal.ofReal c * ∑ i, chartFrameMass (A i) (S i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [←Finset.mul_sum,←(rows i).1,partition _ _ (hs i) (rows i).2]

/-- The total area of finitely many precompact, nondegenerate coordinate
cells, at least one of positive volume, cannot scale by a positive-time
radial factor. Positivity and finiteness are deduced from the chart data. -/
theorem radial_total_area_obstruction {ι : Type} [Fintype ι] (A : ι → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (S C : ι → Set OrbitPlane) (meas : ∀ i, MeasurableSet (S i)) (inside : ∀ i, S i ⊆ C i)
    (compact : ∀ i, IsCompact (C i)) (cont : ∀ i, ContinuousOn (A i) (C i))
    (reg : ∀ i x, x ∈ C i → (A i x).det ≠ 0) (pos : ∃ i, 0 < volume (S i))
    (t : ℝ) (ht : 0 < t)
    (balance : (∑ i, chartFrameMass (A i) (S i)) =
      ENNReal.ofReal (Real.exp (-t)) * ∑ i, chartFrameMass (A i) (S i)) : False := by
  let m := ∑ i, chartFrameMass (A i) (S i)
  have finite : m ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ =>
    (chart_mass_finite _ _ _ (inside i) (compact i) (cont i) (reg i)).ne)
  obtain ⟨i,hi⟩ := pos
  have positive : 0 < m := (chart_mass_positive _ _ _ (meas i) hi (inside i) (compact i) (cont i) (reg i)).trans_le
    (Finset.single_le_sum (f:=fun j => chartFrameMass (A j) (S j)) (fun _ _ => zero_le _) (Finset.mem_univ i))
  have eq := congrArg ENNReal.toReal balance
  change m.toReal = (ENNReal.ofReal (Real.exp (-t)) * m).toReal at eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at eq
  have scale : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have mpos := ENNReal.toReal_pos positive.ne' finite
  nlinarith

end
end Ericksen.Plane
