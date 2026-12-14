import Ericksen.AnalyticCoordinatePrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D}

/-- A continuous, nonzero choice of square root of an analytic real germ
is analytic. Its sign is the one at the specified base point. -/
theorem analytic_of_nonzero_square {u : D→ℝ} (ct : ContinuousAt u z) (nz : u z≠0)
    (square : AnalyticAt ℝ (fun x=>u x^2) z) : AnalyticAt ℝ u z := by
  let v := fun x=>u x/u z
  have vc : ContinuousAt v z := ct.div_const _
  have one : v z=1 := div_self nz
  have near : ∀ᶠ x in 𝓝 z,0<v x := vc.eventually (lt_mem_nhds (one ▸ zero_lt_one))
  have av : AnalyticAt ℝ (fun x=>u x^2/(u z)^2) z := square.div analyticAt_const (pow_ne_zero 2 nz)
  have ap : 0<u z^2/u z^2 := div_pos (sq_pos_of_ne_zero nz) (sq_pos_of_ne_zero nz)
  have lg := (analyticAt_log ap).comp (f:=fun x=>u x^2/(u z)^2) av
  have trial : AnalyticAt ℝ (fun x=>u z*Real.exp (Real.log (u x^2/(u z)^2)/2)) z :=
    analyticAt_const.mul (lg.div analyticAt_const (by norm_num : (2:ℝ)≠0)).rexp'
  apply trial.congr
  filter_upwards [near] with x hx
  change 0<u x/u z at hx
  rw [←div_pow,Real.log_pow]
  norm_num
  rw [Real.exp_log hx]
  field_simp

/-- Recover the second covector of a constant nondegenerate binary form
from the analytic source metric and the analytic first covector. The
chosen test direction pairs nontrivially with the second coordinate axis.
The calculation applies in either signature, including a null first covector. -/
theorem analytic_binary_covector {V : Type*} (A B C : ℝ)
    (α β : V→D→ℝ) (g : V→V→D→ℝ) (u : V)
    (aa : ∀ v,AnalyticAt ℝ (α v) z) (ag : ∀ v,AnalyticAt ℝ (g u v) z)
    (cb : ContinuousAt (β u) z) (nz : B*α u z+C*β u z≠0)
    (metric : ∀ᶠ x in 𝓝 z,∀ v,g u v x=A*α u x*α v x+
      B*(α u x*β v x+β u x*α v x)+C*β u x*β v x) (v : V) : AnalyticAt ℝ (β v) z := by
  let s := fun x=>B*α u x+C*β u x
  have ct : ContinuousAt s z := (continuousAt_const.mul (aa u).continuousAt).add (continuousAt_const.mul cb)
  have sq : AnalyticAt ℝ (fun x=>s x^2) z := by
    apply ((analyticAt_const.mul (ag u)).add (analyticAt_const.mul ((aa u).pow 2)) :
      AnalyticAt ℝ (fun x=>C*g u u x+(B^2-A*C)*(α u x)^2) z).congr
    filter_upwards [metric] with x hx
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at *
    rw [hx u]; dsimp [s]; ring
  have as := analytic_of_nonzero_square ct nz sq
  have nb : ∀ᶠ x in 𝓝 z,s x≠0 := ct.eventually_ne nz
  have ab : AnalyticAt ℝ (β u) z := by
    by_cases c : C=0
    · subst C
      have en : ∀ x,s x=B*α u x := by simp [s]
      have den : 2*s z≠0 := mul_ne_zero (by norm_num) nz
      apply (((ag u).sub (analyticAt_const.mul ((aa u).pow 2))).div (analyticAt_const.mul as) den :
        AnalyticAt ℝ (fun x=>(g u u x-A*(α u x)^2)/(2*s x)) z).congr
      filter_upwards [nb,metric] with x hn hx
      apply (div_eq_iff (mul_ne_zero (by norm_num) hn)).mpr
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
      rw [hx u,en]; ring
    · apply ((as.sub (analyticAt_const.mul (aa u))).div analyticAt_const c :
        AnalyticAt ℝ (fun x=>(s x-B*α u x)/C) z).congr
      exact Filter.Eventually.of_forall fun x=>(div_eq_iff c).mpr (by dsimp [s]; ring)
  apply (((ag v).sub (((analyticAt_const.mul (aa u)).add (analyticAt_const.mul ab)).mul (aa v))).div as nz :
    AnalyticAt ℝ (fun x=>(g u v x-(A*α u x+B*β u x)*α v x)/s x) z).congr
  filter_upwards [nb,metric] with x hn hx
  apply (div_eq_iff hn).mpr
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  rw [hx v]; dsimp [s]; ring
end
end Ericksen.OneTwist
