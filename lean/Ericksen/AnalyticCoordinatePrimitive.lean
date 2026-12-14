import Ericksen.AnalyticSegmentReadings
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory
noncomputable section

/-- A differentiable scalar whose coordinate gradient agrees near the mark
with analytic functions is itself analytic. Integrating the analytic segment
readings recovers the actual scalar, including its constant of integration. -/
theorem analytic_coordinate_primitive {ι : Type*} [Fintype ι] {z : ι→ℝ}
    {f : (ι→ℝ)→ℝ} {a : ι→(ι→ℝ)→ℝ} (an : ∀ i,AnalyticAt ℝ (a i) z)
    (law : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ f x ∧ ∀ v,fderiv ℝ f x v=∑ i,v i*a i x) :
    AnalyticAt ℝ f z := by
  choose A smooth recover using fun i=>analytic_segment_reading (an i)
  let b (h : ι→ℝ) := f z+∑ i,h i*netPrimitive (A i h) 1
  have ab : AnalyticAt ℝ b 0 := by
    apply analyticAt_const.add
    apply Finset.analyticAt_sum
    intro i _
    apply ((ContinuousLinearMap.proj i : (ι→ℝ) →L[ℝ] ℝ).analyticAt 0).mul
    exact ((ContinuousMap.evalCLM ℝ (1:unitInterval) (M:=ℝ)).analyticAt _).comp
      ((netPrimitive.analyticAt _).comp (smooth i))
  have eq : ∀ᶠ h in 𝓝 0,b h=f (z+h) := by
    filter_upwards [net_segment_near law,eventually_all.mpr recover] with h hy ra
    let r (i : ι) (s : ℝ) := h i*netPathExtend (A i h) s
    have ct (i) : Continuous (r i) := continuous_const.mul ((A i h).continuous.comp continuous_projIcc)
    have ode (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ=>f (z+s • h)) (∑ i,r i s) s := by
      rw [uIcc_of_le zero_le_one] at hs
      let t : unitInterval := ⟨s,hs⟩
      have dx : HasDerivAt (fun s : ℝ=>z+s • h) h s := by simpa using ((hasDerivAt_id s).smul_const h).const_add z
      have der := (hy t).1.hasFDerivAt.comp_hasDerivAt s dx
      rw [(hy t).2 h] at der
      convert der using 1
      apply Finset.sum_congr rfl; intro i _
      apply congrArg (h i * ·)
      change A i h (Set.projIcc 0 1 zero_le_one s)=_
      rw [Set.projIcc_of_mem _ hs]; exact ra i t
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt ode ((continuous_finset_sum _ fun i _=>ct i).intervalIntegrable _ _)
    rw [intervalIntegral.integral_finset_sum (fun i _=>(ct i).intervalIntegrable _ _)] at ft
    simp only [zero_smul,one_smul,add_zero] at ft
    change f z+_=_
    have sum : (∑ i,h i*netPrimitive (A i h) 1)=f (z+h)-f z := by
      simpa only [r,intervalIntegral.integral_const_mul,net_primitive_apply] using ft
    rw [sum]; abel
  have shift : AnalyticAt ℝ (fun x : ι→ℝ=>x-z) z := analyticAt_id.sub analyticAt_const
  apply ((show AnalyticAt ℝ b (z-z) by rwa [sub_self]).comp (f:=fun x=>x-z) shift).congr
  have lim : Tendsto (fun x : ι→ℝ=>x-z) (𝓝 z) (𝓝 0) := by simpa using shift.continuousAt.tendsto
  filter_upwards [lim.eventually eq] with x hx
  simpa [Function.comp_def] using hx
end
end Ericksen.OneTwist
