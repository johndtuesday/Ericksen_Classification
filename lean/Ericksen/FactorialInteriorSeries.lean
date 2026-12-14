import Ericksen.RayTaylorDerivatives

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff NNReal ENNReal
noncomputable section

/-- The multilinear Taylor coefficients of a Cartesian placement at the mark. -/
def spatialTaylorSeries (F : V → V) (x : V) : FormalMultilinearSeries ℝ V V :=
  fun n => ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n F x

/-- Local factorial bounds on every spatial derivative give a convergent
Fréchet power series representing the placement at its center. The estimate
must hold throughout the interior ball. -/
theorem analytic_of_interior_factorial {F : V→V} {x : V} {r C A : ℝ}
    (hr : 0<r) (hc : 0≤C) (ha : 0<A) (sf : ContDiffOn ℝ ∞ F (Metric.ball x r))
    (est : ∀ z∈Metric.ball x r, ∀ n : ℕ, ‖iteratedFDeriv ℝ n F z‖≤C*(n.factorial:ℝ)*A^n) :
    AnalyticAt ℝ F x := by
  let R : ℝ≥0 := ⟨min r A⁻¹, le_of_lt (lt_min hr (inv_pos.mpr ha))⟩
  let p := spatialTaylorSeries F x
  have rpos : 0 < R := lt_min hr (inv_pos.mpr ha)
  have ar : A*(R:ℝ)≤1 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right r A⁻¹) ha.le
    simpa [R, mul_inv_cancel₀ ha.ne'] using h
  have rad : (R:ℝ≥0∞)≤p.radius := by
    apply p.le_radius_of_bound C
    intro n
    have pos : 0<(n.factorial:ℝ) := by positivity
    have bound : ‖p n‖ ≤ C*A^n := by
      calc
        ‖p n‖ ≤ ‖((n.factorial:ℝ)⁻¹)‖*‖iteratedFDeriv ℝ n F x‖ := ContinuousMultilinearMap.opNorm_smul_le ((n.factorial:ℝ)⁻¹) (iteratedFDeriv ℝ n F x)
        _ = (n.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ n F x‖ := by rw [Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
        _ ≤ (n.factorial:ℝ)⁻¹*(C*(n.factorial:ℝ)*A^n) :=
          mul_le_mul_of_nonneg_left (est x (Metric.mem_ball_self hr) n) (by positivity)
        _ = _ := by field_simp; ring
    calc
      _ ≤ C*A^n*(R:ℝ)^n := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = C*(A*(R:ℝ))^n := by ring
      _ ≤ C := mul_le_of_le_one_right hc (pow_le_one₀ (by positivity) ar)
  refine ⟨p,R,rad,ENNReal.coe_pos.mpr rpos,?_⟩
  intro v hv
  have small : ‖v‖<(R:ℝ) := by simpa only [Metric.emetric_ball_nnreal,mem_ball_zero_iff] using hv
  have inside : ‖v‖<r := small.trans_le (min_le_left _ _)
  have rate : A*‖v‖<1 := (mul_lt_mul_of_pos_left small ha).trans_le ar
  have shift := tendsto_add_atTop_nat 1
  have geometric := (tendsto_self_mul_const_pow_of_lt_one (mul_nonneg ha.le (norm_nonneg v)) rate).comp shift
  have zero : Tendsto (fun n : ℕ => C*(n+1:ℕ)*(A*‖v‖)^(n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_assoc] using geometric.const_mul C
  let S := fun n : ℕ => ∑ i∈Finset.range (n+1),p i (fun _ =>v)
  have target : Tendsto S atTop (𝓝 (F (x+v))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) _ zero
    intro n
    rw [norm_sub_rev]
    exact factorial_segment_remainder inside sf est n
  have power := p.hasSum (EMetric.ball_subset_ball rad hv)
  have same := tendsto_nhds_unique (power.tendsto_sum_nat.comp shift) target
  exact same ▸ power

end
end Ericksen.Variable
