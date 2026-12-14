import Ericksen.ShellCoverData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- A compact rectangle of lifted longitude, cutting the two poles at the
same angular distance. -/
def shellBand (δ L : ℝ) : Set (ℝ × ℝ) := Icc (δ,-L) (Real.pi-δ,L)

/-- A positive polar cut places the entire compact rectangle in the open cover. -/
theorem shell_band_subset (δ L : ℝ) (hd : 0<δ) : shellBand δ L⊆shellStrip :=
  fun _ h=>⟨⟨lt_of_lt_of_le hd h.1.1,lt_of_le_of_lt h.2.1 (sub_lt_self _ hd)⟩,mem_univ _⟩

/-- The angular half-width and reciprocal polar cuts give a simultaneous
exhaustion of the unbounded open strip for its restricted volume. -/
theorem shell_band_exhaustion :
    AECover (volume.restrict shellStrip) atTop (fun n : ℕ=>shellBand (1/((n:ℝ)+1)) (n+1)) := by
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet shellStrip)] with z hz
    have d:=tendsto_one_div_add_atTop_nhds_zero_nat
    have growth : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [d.eventually_lt_const hz.1.1,d.eventually_lt_const (sub_pos.mpr hz.1.2),growth.eventually_ge_atTop |z.2|] with n a b c
    exact ⟨⟨a.le,by linarith [neg_abs_le z.2]⟩,⟨by linarith,le_trans (le_abs_self _) c⟩⟩
  · exact fun _=>measurableSet_Icc

/-- A uniform bound for compact band integrals of a nonnegative continuous
density implies its integrability on the entire open spherical cover. -/
theorem shell_integrable_of_band_bound (e : ℝ × ℝ → ℝ) (B : ℝ) (sm : ContinuousOn e shellStrip)
    (pos : ∀ z∈shellStrip,0≤e z)
    (bound : ∀ n : ℕ,(∫ z in shellBand (1/((n:ℝ)+1)) (n+1),e z)≤B) : IntegrableOn e shellStrip := by
  have incl (n : ℕ) : shellBand (1/((n:ℝ)+1)) (n+1)⊆shellStrip:=shell_band_subset _ _ (by positivity)
  apply shell_band_exhaustion.integrable_of_integral_bounded_of_nonneg_ae B
  · intro n;unfold IntegrableOn;rw [Measure.restrict_restrict_of_subset (incl n)]
    exact (sm.mono (incl n)).integrableOn_compact isCompact_Icc
  · exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet shellStrip)).mono pos
  · apply Eventually.of_forall;intro n;rw [Measure.restrict_restrict_of_subset (incl n)];exact bound n

/-- The polar edges in this exhaustion have bounded total weighted
length. Their flux weight is the square of the sine of the cut angle. -/
theorem shell_cut_cost {L : ℝ} (hl : 1≤L) : L*(Real.sin (1/L))^2≤1 := by
  have lp : 0<L:=by linarith
  have d : 0<1/L:=by positivity
  have d1 : 1/L≤1:=by exact (div_le_one lp).mpr hl
  have s:=Real.sin_pos_of_pos_of_lt_pi d (lt_of_le_of_lt d1 (by linarith [Real.pi_gt_three]))
  have v:=Real.sin_le d.le
  have v1:=Real.sin_le_one (1/L)
  have k : (Real.sin (1/L))^2≤1/L:=by nlinarith [mul_nonneg s.le (sub_nonneg.mpr v1)]
  calc L*(Real.sin (1/L))^2 ≤ L*(1/L) := mul_le_mul_of_nonneg_left k lp.le
       _ = 1 := by field_simp
end
end Ericksen.Plane.Dilation
