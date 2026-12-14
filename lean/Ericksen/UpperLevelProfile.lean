import Ericksen.AxisCutoff

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

/-- Compactly supported continuous approximation to the strict upper-level indicator. -/
def levelGate (n : ℕ) (t : ℝ) :=
  Real.smoothTransition (((n:ℝ)+1)*t) * Real.smoothTransition ((n:ℝ)+1-t)

/-- Bounded C¹ approximation to the positive part, obtained by integrating the gate. -/
def levelProfile (n : ℕ) (t : ℝ) := ∫ s in (0:ℝ)..t, levelGate n s

private theorem gate_cont (n : ℕ) : Continuous (levelGate n) := (Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))

private theorem gate_bounds (n : ℕ) (s : ℝ) : 0 ≤ levelGate n s ∧ levelGate n s ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

private theorem gate_zero (n : ℕ) {s : ℝ} (h : s ≤ 0) : levelGate n s = 0 := by
  simp [levelGate,Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n:ℝ)+1) h)]

private theorem profile_deriv (n : ℕ) (t : ℝ) : HasDerivAt (levelProfile n) (levelGate n t) t :=
  intervalIntegral.integral_hasDerivAt_right ((gate_cont n).intervalIntegrable ..)
    (gate_cont n).stronglyMeasurable.stronglyMeasurableAtFilter (gate_cont n).continuousAt

private theorem profile_c1 (n : ℕ) : ContDiff ℝ 1 (levelProfile n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (profile_deriv n t).differentiableAt,?_⟩
  simpa only [funext (fun t => (profile_deriv n t).deriv)] using gate_cont n

private theorem profile_zero (n : ℕ) {t : ℝ} (ht : t ≤ 0) : levelProfile n t = 0 := by
  rw [levelProfile,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht]
  have z : (∫ s in Ioc t (0:ℝ), levelGate n s) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun s hs => gate_zero n hs.2
  simp [z]

private theorem profile_size (n : ℕ) (t : ℝ) : |levelProfile n t| ≤ max t 0 := by
  by_cases pos : 0 ≤ t
  · rw [max_eq_left pos]
    have nn := intervalIntegral.integral_nonneg_of_forall (μ := volume) pos (fun s => (gate_bounds n s).1)
    rw [levelProfile,abs_of_nonneg nn]
    have up := intervalIntegral.integral_mono_on (μ := volume) pos ((gate_cont n).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun s _ => (gate_bounds n s).2)
    simpa [levelProfile] using up
  · simp [profile_zero n (le_of_not_ge pos),max_eq_right (le_of_not_ge pos)]

private theorem profile_bounded (n : ℕ) (t : ℝ) : |levelProfile n t| ≤ (n:ℝ)+1 := by
  let b := (n:ℝ)+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  by_cases ht : t ≤ b
  · exact (profile_size n t).trans (max_le ht hb)
  · have bt := (le_of_not_ge ht)
    have tail : (∫ s in b..t, levelGate n s) = 0 := by
      rw [intervalIntegral.integral_of_le bt]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      simp [levelGate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (show (n:ℝ)+1 ≤ s from hs.1.le))]
    have eq := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((gate_cont n).intervalIntegrable 0 b)
      ((gate_cont n).intervalIntegrable b t)
    rw [tail,add_zero] at eq
    simpa [levelProfile,←eq,max_eq_left hb] using profile_size n b

private theorem gate_limit (t : ℝ) :
    Tendsto (fun n => levelGate n t) atTop (𝓝 (if 0<t then 1 else 0)) := by
  split_ifs with h
  · apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_ge (max (1/t) (t+1))
    filter_upwards [eventually_ge_atTop N] with n hn
    have big := hN.trans (Nat.cast_le.mpr hn : (N:ℝ) ≤ n)
    have one : 1 ≤ ((n:ℝ)+1)*t := by
      have m := (div_le_iff₀ h).mp ((le_max_left ..).trans big)
      linarith
    have two : 1 ≤ (n:ℝ)+1-t := by linarith [(le_max_right (1/t) (t+1)).trans big]
    simp [levelGate,Real.smoothTransition.one_of_one_le one,Real.smoothTransition.one_of_one_le two]
  · simpa only [gate_zero _ (le_of_not_gt h)] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))

private theorem profile_limit (t : ℝ) : Tendsto (fun n => levelProfile n t) atTop (𝓝 (max t 0)) := by
  by_cases pos : 0 < t
  · let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
    have d := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n s => levelGate n s)
      (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun n => (gate_cont n).aestronglyMeasurable)
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
      (fun n => Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (gate_bounds n s).1]; exact (gate_bounds n s).2)
      (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=t))] with s hs
          simpa [hs.1] using gate_limit s)
    simpa [levelProfile,intervalIntegral.integral_of_le pos.le,μ,max_eq_left pos.le,Real.volume_real_Ioc_of_le pos.le] using d
  · simp only [profile_zero _ (le_of_not_gt pos),max_eq_right (le_of_not_gt pos)]
    exact tendsto_const_nhds

/-- A single sequence of bounded C¹ profiles approximates the positive part
and its strict-level derivative, including the value zero at the threshold. -/
theorem upper_level_approximation :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 1 (F n)) ∧
      (∀ n t, |F n t| ≤ (n:ℝ)+1 ∧ |F n t| ≤ max t 0 ∧ |deriv (F n) t| ≤ 1) ∧
      ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (max t 0)) ∧
        Tendsto (fun n => deriv (F n) t) atTop (𝓝 (if 0<t then 1 else 0)) := by
  refine ⟨levelProfile,profile_c1,fun n t => ⟨profile_bounded n t,profile_size n t,?_⟩,
    fun t => ⟨profile_limit t,?_⟩⟩
  · rw [(profile_deriv n t).deriv,abs_of_nonneg (gate_bounds n t).1]
    exact (gate_bounds n t).2
  · simpa only [fun n => (profile_deriv n t).deriv] using gate_limit t

/-- The explicit profiles vanish with their derivative on the entire closed
inactive half-line. The derivative bound is uniform, including at the level. -/
theorem strict_level_profile (n : ℕ) :
    ContDiff ℝ 1 (levelProfile n) ∧
    (∀ t, |levelProfile n t| ≤ (n:ℝ)+1 ∧ |levelProfile n t| ≤ max t 0 ∧
      |deriv (levelProfile n) t| ≤ 1 ∧ (t ≤ 0 → deriv (levelProfile n) t = 0)) ∧
    ∀ t, Tendsto (fun j => levelProfile j t) atTop (𝓝 (max t 0)) := by
  refine ⟨profile_c1 n,fun t => ⟨profile_bounded n t,profile_size n t,?_,?_⟩,profile_limit⟩
  · rw [(profile_deriv n t).deriv,abs_of_nonneg (gate_bounds n t).1]
    exact (gate_bounds n t).2
  · intro ht
    rw [(profile_deriv n t).deriv,gate_zero n ht]

end
end Ericksen.Plane.RadialLift
