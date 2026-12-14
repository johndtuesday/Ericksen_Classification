import Ericksen.PhysicalInwardStrip

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary power series at zero, with vector coefficients in a real normed space. -/
def InwardPower (f : ℝ → E) (a : ℕ → E) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n : ℕ => t^n • a n) (f t)

/-- The normalized one-dimensional multilinear representative of ordinary coefficients. -/
def inwardOrdinarySeries (a : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

/-- The ordinary and multilinear definitions give the same analytic germ. -/
theorem inward_power_iff {f : ℝ → E} {a : ℕ → E} :
    InwardPower f a ↔ HasFPowerSeriesAt f (inwardOrdinarySeries a) 0 := by
  rw [hasFPowerSeriesAt_iff]
  simp [InwardPower,inwardOrdinarySeries,FormalMultilinearSeries.coeff]

/-- A scalar-parameter analytic germ determines all its ordinary vector coefficients. -/
theorem inward_power_unique {f g : ℝ → E} {a b : ℕ → E}
    (h : InwardPower f a) (j : InwardPower g b) (eq : f =ᶠ[𝓝 0] g) : a=b := by
  have e := (inward_power_iff.mp h).eq_formalMultilinearSeries_of_eventually (inward_power_iff.mp j) eq
  funext n
  simpa [inwardOrdinarySeries] using congrArg (fun p : FormalMultilinearSeries ℝ ℝ E => p n fun _ => (1:ℝ)) e

/-- Finite sums of analytic germs add their coefficients at each order. -/
theorem inward_power_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → E} {a : ι → ℕ → E}
    (h : ∀ i∈S,InwardPower (f i) (a i)) :
    InwardPower (fun t => ∑ i∈S,f i t) (fun n => ∑ i∈S,a i n) := by
  classical
  filter_upwards [(eventually_all_finset S).2 h] with t ht
  simpa only [Finset.smul_sum] using hasSum_sum (s:=S) ht

/-- A constant scaling acts on every coefficient. -/
theorem inward_power_smul {f : ℝ → E} {a : ℕ → E} (h : InwardPower f a) (c : ℝ) :
    InwardPower (fun t => c • f t) (fun n => c • a n) := by
  filter_upwards [h] with t ht
  simpa only [smul_comm c] using ht.const_smul c

/-- Subtraction of analytic germs subtracts each ordinary coefficient. -/
theorem inward_power_sub {f g : ℝ → E} {a b : ℕ → E} (h : InwardPower f a) (j : InwardPower g b) :
    InwardPower (fun t => f t-g t) (fun n => a n-b n) := by
  filter_upwards [h,j] with t hf hg
  simpa only [smul_sub] using hf.sub hg

/-- Differentiation shifts the series by one and inserts the exponent as a multiplier. -/
theorem inward_power_derivative [CompleteSpace E] {f : ℝ → E} {a : ℕ → E} (h : InwardPower f a) :
    InwardPower (deriv f) (fun n => ((n+1:ℕ):ℝ) • a (n+1)) := by
  obtain ⟨ρ,hp⟩ := inward_power_iff.mp h
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp.fderiv.hasFPowerSeriesAt] with t ht
  have val := (ContinuousLinearMap.apply ℝ E (1:ℝ)).hasSum ht
  change HasSum _ (fderiv ℝ f t 1)
  convert val using 1
  funext n
  change _ = ((t-0)^n • (inwardOrdinarySeries a).derivSeries.coeff n) 1
  rw [sub_zero,ContinuousLinearMap.smul_apply,FormalMultilinearSeries.derivSeries_coeff_one,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp [FormalMultilinearSeries.coeff,inwardOrdinarySeries]

/-- The Euler derivative multiplies the coefficient of degree n by n, including degree zero. -/
theorem inward_power_euler [CompleteSpace E] {f : ℝ → E} {a : ℕ → E} (h : InwardPower f a) :
    InwardPower (fun t => t • deriv f t) (fun n => (n:ℝ) • a n) := by
  filter_upwards [inward_power_derivative h] with t ht
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [sum_range_one,pow_zero,Nat.cast_zero,zero_smul,one_smul,sub_zero,
    pow_succ',mul_smul] using ht.const_smul t

end
end Ericksen.Plane.CylinderModes
