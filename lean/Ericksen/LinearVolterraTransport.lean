import Ericksen.FlatPhysicalCover
import Ericksen.PathSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Frame Ericksen.Plane
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration of a continuous matrix coefficient against a vector path on
the closed unit interval. Both arguments use the supremum norm. -/
def transportKernel (A : Arc (E →L[ℝ] E)) : Arc E →L[ℝ] Arc E :=
  volterra.comp ((pathLinearAction (I:=UnitTime) (E:=E) (F:=E)) A)

/-- The nth Volterra iterate gains tⁿ/n! uniformly on the closed segment. -/
theorem transport_kernel_iterate (A : Arc (E →L[ℝ] E)) (v : Arc E) (n : ℕ) (t : UnitTime) :
    ‖((transportKernel A)^n) v t‖ ≤ (‖A‖ ^ n / n.factorial * ‖v‖) * t.val^n := by
  induction n generalizing t with
  | zero => simpa using v.norm_coe_le_norm t
  | succ n ih =>
    let f:=(pathLinearAction (I:=UnitTime) (E:=E) (F:=E)) A (((transportKernel A)^n) v)
    let B:=‖A‖*(‖A‖^n/n.factorial*‖v‖)
    have cf : Continuous (fun s=>f (clampTime s)) := f.continuous.comp continuous_projIcc
    have bound (s : ℝ) (hs : s∈Icc 0 t.val) : ‖f (clampTime s)‖≤B*s^n := by
      let q : UnitTime:=⟨s,hs.1,hs.2.trans t.2.2⟩
      have eq : clampTime s=q := projIcc_of_mem _ q.property
      rw [eq]
      change ‖A q _‖≤_
      exact ((A q).le_opNorm _).trans ((mul_le_mul (A.norm_coe_le_norm q) (ih q)
        (norm_nonneg _) (norm_nonneg A)).trans_eq (mul_assoc ..).symm)
    rw [pow_succ']
    change ‖∫ s in (0:ℝ)..t.val,f (clampTime s)‖≤_
    calc
      _ ≤ ∫ s in (0:ℝ)..t.val,‖f (clampTime s)‖ := intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ s in (0:ℝ)..t.val,B*s^n := intervalIntegral.integral_mono_on t.2.1
        (cf.norm.intervalIntegrable ..) ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable ..) bound
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow]
        simp only [Nat.succ_eq_add_one,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,
          Nat.cast_mul,Nat.cast_succ,pow_succ ‖A‖]
        dsimp [B];simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- A summable sequence of powers gives a two-sided inverse to 1−K,
even when the norm of K itself exceeds one. -/
theorem summable_kernel_resolvent {R : Type} [NormedRing R] (K : R)
    (sum : Summable (fun n : ℕ=>K^n)) : IsUnit (1-K) := by
  let S:=∑' n : ℕ,K^n
  have tail : (∑' n : ℕ,K^(n+1))=S-1 := by
    change _=(∑' n : ℕ,K^n)-1
    have h : S=1+∑' n : ℕ,K^(n+1) := by simpa only [pow_zero] using sum.tsum_eq_zero_add
    exact by rw [show (∑' n : ℕ,K^n)=1+∑' n : ℕ,K^(n+1) from h];abel
  have left : K*S=S-1 := by
    calc
      K*S=∑' n : ℕ,K*K^n := (sum.tsum_mul_left K).symm
      _ = _ := (tsum_congr fun n=>(pow_succ' K n).symm).trans tail
  have right : S*K=S-1 := by
    calc
      S*K=∑' n : ℕ,K^n*K := (sum.tsum_mul_right K).symm
      _ = _ := (tsum_congr fun n=>(pow_succ K n).symm).trans tail
  refine ⟨⟨1-K,S,?_,?_⟩,rfl⟩
  · rw [sub_mul,one_mul,left];abel
  · rw [mul_sub,mul_one,right];abel

/-- Uniform factorial bound for the operator powers on path space. -/
theorem transport_kernel_power_norm (A : Arc (E →L[ℝ] E)) (n : ℕ) :
    ‖(transportKernel A)^n‖≤‖A‖^n/n.factorial := by
  let M : ℝ := ‖A‖^n/n.factorial
  have hm : 0≤M := div_nonneg (pow_nonneg (norm_nonneg A) n) (Nat.cast_nonneg n.factorial)
  apply ContinuousLinearMap.opNorm_le_bound ((transportKernel A)^n) hm
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hm (norm_nonneg v))).mpr
  intro t
  exact (transport_kernel_iterate A v n t).trans (mul_le_of_le_one_right (mul_nonneg hm (norm_nonneg v))
    (pow_le_one₀ t.2.1 t.2.2))

/-- For every continuous coefficient, identity minus the Volterra kernel
is invertible on the Banach space of paths, with no smallness restriction. -/
theorem transport_kernel_unit [CompleteSpace E] (A : Arc (E →L[ℝ] E)) :
    IsUnit (1-transportKernel A) :=
  summable_kernel_resolvent (R:=Arc E →L[ℝ] Arc E) (transportKernel A) (Summable.of_norm_bounded (E:=Arc E →L[ℝ] Arc E) (f:=fun n : ℕ=>(transportKernel A)^n)
    (fun n : ℕ=>‖A‖^n/n.factorial) (Real.summable_pow_div_factorial ‖A‖) (transport_kernel_power_norm A))
end
end Ericksen.OneTwist
