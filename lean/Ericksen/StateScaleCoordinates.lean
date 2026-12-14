import Ericksen.PositiveProjectiveCharts

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility
open scoped ContDiff

/-- Real logarithmic scale recovered from one Cartesian state coordinate. -/
def stateLogScale (j : Fin 17) (S : Vec 17) := Real.log |S j|/(weight j : ℝ)

/-- The logarithmic scale is smooth on both real sign branches. -/
theorem state_log_scale_smooth (j : Fin 17) (S : Vec 17) (nz : S j≠0) : ContDiffAt ℝ ∞ (stateLogScale j) S := by
  change ContDiffAt ℝ ∞ (fun x : Vec 17 => Real.log |x j| / (weight j : ℝ)) S
  simp only [stateLogScale,Real.log_abs]
  let p : Vec 17 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h : ContDiffAt ℝ ∞ (fun x : Vec 17 => Real.log (x j)) S := (Real.contDiffAt_log.mpr nz).comp S p.contDiff.contDiffAt
  exact h.div_const _

/-- An exponential dilation adds its real parameter to the logarithmic scale. -/
theorem state_log_scale_add (j : Fin 17) (S : Vec 17) (nz : S j≠0) (a : ℝ) :
    stateLogScale j (dilation (Real.exp a) S)=a+stateLogScale j S := by
  simp only [stateLogScale,Real.log_abs,dilation,Real.log_mul (pow_ne_zero _ (Real.exp_pos _).ne') nz,
    Real.log_pow,Real.log_exp]
  field_simp [show (weight j:ℝ)≠0 by exact_mod_cast (state_weight_pos j).ne']
  ring

/-- Recover the original state from its signed representative and its
logarithmic scale. This reconstruction identity also holds at a zero pivot. -/
theorem state_from_projective_scale (j : Fin 17) (S : Vec 17) :
    dilation (Real.exp (stateLogScale j S)) (projectiveSlice j S)=S := by
  ext i
  simp only [dilation,projectiveSlice,stateLogScale,neg_div,Real.exp_neg,inv_pow]
  field_simp

/-- A signed representative has logarithmic scale zero; subsequently
dilating it recovers the full real scale parameter exactly. -/
theorem scale_of_projective_lift (j : Fin 17) (S : Vec 17) (nz : S j≠0) (a : ℝ) :
    stateLogScale j (dilation (Real.exp a) (projectiveSlice j S))=a := by
  have read := projective_selected_slot j S nz
  have non : projectiveSlice j S j≠0 := read ▸ div_ne_zero nz (abs_ne_zero.mpr nz)
  rw [state_log_scale_add j _ non,stateLogScale,read,abs_div,abs_abs,div_self (abs_ne_zero.mpr nz)]
  simp

end
end Ericksen.Plane
