import Ericksen.WorkProjectiveClosure
import Mathlib.Analysis.Calculus.Taylor
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- A nonnegative scalar germ with zero value and vanishing first and
second derivatives has vanishing third derivative. The two signs of
elapsed time supply opposite bounds on the cubic Taylor coefficient. -/
theorem cubic_boundary_contact {f : ℝ → ℝ} (reg : ContDiff ℝ 3 f)
    (nonneg : ∀ᶠ t in 𝓝 0,0≤f t) (base : f 0=0) (first : deriv f 0=0)
    (second : iteratedDeriv 2 f 0=0) : iteratedDeriv 3 f 0=0 := by
  let c:=iteratedDeriv 3 f 0/6
  have poly (x : ℝ) : taylorWithinEval f 3 univ 0 x=x^3*c := by
    norm_num [taylorWithinEval_succ,iteratedDerivWithin_univ,iteratedDeriv_one,
      base,first,second,c,Nat.factorial,smul_eq_mul]
    ring
  have rem := taylor_tendsto (n:=3) convex_univ (mem_univ (0:ℝ)) reg.contDiffOn
  simp only [nhdsWithin_univ,sub_zero,smul_eq_mul,poly] at rem
  have side (s : Set ℝ) (nz : ∀ᶠ x in 𝓝[s] (0:ℝ),x≠0) :
      Tendsto (fun x=>f x/x^3) (𝓝[s] 0) (𝓝 c) := by
    have h := (rem.mono_left (nhdsWithin_le_nhds (s:=s))).add_const c
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [nz] with t ht
    field_simp [ht]
    ring
  have plus : 0≤c := by
    apply ge_of_tendsto (side (Ioi 0) (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (show 0<x from hx).ne'))
    filter_upwards [self_mem_nhdsWithin,nonneg.filter_mono nhdsWithin_le_nhds] with t ht h
    exact div_nonneg h (pow_nonneg (le_of_lt ht) 3)
  have minus : c≤0 := by
    apply le_of_tendsto (side (Iio 0) (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (show x<0 from hx).ne))
    filter_upwards [self_mem_nhdsWithin,nonneg.filter_mono nhdsWithin_le_nhds] with t ht h
    exact div_nonpos_of_nonneg_of_nonpos h (Odd.pow_nonpos (by decide : Odd 3) (le_of_lt ht))
  dsimp [c] at plus minus
  linarith
end
end Ericksen.OneTwist
