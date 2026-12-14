import Ericksen.PolarRadialLabelSelection
import Mathlib.Analysis.ODE.Gronwall
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame

/-- Reparameterizing own-line transport by radius gives the
inverse-square radial equation with a bounded relative error. The radial
director may have either sign, and the twist may vanish at the mark. -/
theorem pole_own_line_radial_residual {u r h v d c M : ℝ} (pc : 0<c)
    (radial : c≤|r|) (transport : r*v= -2*h*d) (divergence : |d-r/u|≤M) :
    |v+(2/u)*h|≤(2*M/c)*|h| := by
  have id : r*(v+(2/u)*h)= -2*h*(d-r/u) := by rw [mul_add,transport];ring
  have normId:=congrArg abs id
  norm_num only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at normId
  have le : c*|v+(2/u)*h|≤2*|h| *M := calc
    _ ≤ |r| *|v+(2/u)*h| := mul_le_mul_of_nonneg_right radial (abs_nonneg _)
    _ = _ := normId
    _ ≤ _ := mul_le_mul_of_nonneg_left divergence (by positivity)
  calc
    _ ≤ (2*|h| *M)/c := (le_div_iff₀ pc).mpr (by simpa [mul_comm] using le)
    _ = _ := by ring

/-- Integrating a relative radial transport error gives the inverse-square
lower bound between any two positive radii, with the exponential loss shown
explicitly. The proof works through zeros without differentiating log|h|. -/
theorem pole_principal_line_growth {h v : ℝ → ℝ} {u U C : ℝ} (pu : 0<u) (order : u≤U)
    (reg : ∀ t,t∈Icc u U → HasDerivAt h (v t) t)
    (law : ∀ t,t∈Icc u U → |v t+(2/t)*h t|≤C*|h t|) :
    U^2*|h U|≤u^2*|h u| *Real.exp (C*(U-u)) := by
  let f (t : ℝ):=t^2*h t
  let df (t : ℝ):=2*t*h t+t^2*v t
  have der (t : ℝ) (ht : t∈Icc u U) : HasDerivAt f (df t) t := by
    convert (((hasDerivAt_id' t).pow 2).mul (reg t ht)) using 1;dsimp [df];ring
  have bound (t : ℝ) (ht : t∈Ico u U) : ‖df t‖≤C*‖f t‖+0 := by
    have pt:=pu.trans_le ht.1
    have eq : df t=t^2*(v t+(2/t)*h t) := by dsimp [df];field_simp;ring
    rw [eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg t),add_zero]
    calc
      _ ≤ t^2*(C*|h t|) := mul_le_mul_of_nonneg_left (law t ⟨ht.1,ht.2.le⟩) (sq_nonneg t)
      _ = _ := by simp [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg t)];ring
  have gr:=norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (le_rfl : ‖f u‖≤‖f u‖)
    bound U (right_mem_Icc.mpr order)
  simpa [f,Real.norm_eq_abs,abs_mul,gronwallBound_ε0] using gr

/-- Along any principal line continued to every positive inward radius,
bounded twist and a bounded relative transport error force zero starting
twist. No regularity of the line or the twist at the axis is required. -/
theorem pole_bounded_line_twist_zero {h v : ℝ → ℝ} {U C M : ℝ} (pU : 0<U) (pC : 0≤C)
    (reg : ∀ t,t∈Ioc 0 U → HasDerivAt h (v t) t)
    (law : ∀ t,t∈Ioc 0 U → |v t+(2/t)*h t|≤C*|h t|)
    (bounded : ∀ t,t∈Ioc 0 U → |h t|≤M) : h U=0 := by
  have small : Tendsto (fun u : ℝ => u^2*(M*Real.exp (C*U))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.pow 2).mul continuous_const).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have z : U^2*|h U|≤0 := by
    apply ge_of_tendsto small
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pU).filter_mono nhdsWithin_le_nhds] with u hu hU
    have pu : 0<u := hu
    have lt (t : ℝ) (ht : t∈Icc u U) : t∈Ioc 0 U := ⟨pu.trans_le ht.1,ht.2⟩
    apply (pole_principal_line_growth pu hU.le (fun t ht => reg t (lt t ht)) (fun t ht => law t (lt t ht))).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
    apply mul_le_mul (bounded u ⟨pu,hU.le⟩) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((abs_nonneg _).trans (bounded u ⟨pu,hU.le⟩))
    exact mul_le_mul_of_nonneg_left (sub_le_self _ pu.le) pC
  by_contra hn;exact (not_lt_of_ge z) (mul_pos (sq_pos_of_pos pU) (abs_pos.mpr hn))
end
end Ericksen.Plane.Dilation
