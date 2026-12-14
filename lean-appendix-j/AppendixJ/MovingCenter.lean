import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- C1–C4, after the divisor and residue theorems on the complete curve.
The finite set includes all poles and zeros of the two chosen meromorphic frames. -/
theorem rate_from_residues {ι : Type*} (points : Finset ι)
    (ordK ordL : ι → ℤ) (l j : ℤ) (rate : ℂ) (positive : 0 < l) (generated : 0 ≤ j)
    (degreeK : ∑ i ∈ points, ordK i = -l-j) (degreeL : ∑ i ∈ points, ordL i = l)
    (residues : ∑ i ∈ points, ((ordK i : ℂ) - rate * ordL i) = 0) :
    rate = -(1 : ℂ) - (j : ℂ) / l ∧ -(1 : ℝ) - (j : ℝ) / l ≤ -1 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at residues
  have hk : ∑ i ∈ points, (ordK i : ℂ) = -(l : ℂ) - (j : ℂ) := by exact_mod_cast degreeK
  have hl : ∑ i ∈ points, (ordL i : ℂ) = (l : ℂ) := by exact_mod_cast degreeL
  rw [hk, hl] at residues
  constructor
  · have nz : (l : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
    field_simp [nz]
    linear_combination -residues
  · have hn : 0 ≤ (j : ℝ) / l := div_nonneg (by exact_mod_cast generated) (by exact_mod_cast positive.le)
    linarith

/-- The two nonzero determinants in C7 follow from the degree bound. -/
theorem center_determinants_nonzero {rate : ℝ} (bound : rate ≤ -1) :
    rate * (rate-2) ≠ 0 ∧ -rate * (2*rate-1) ≠ 0 := by
  constructor <;> apply mul_ne_zero <;> linarith

/-- C6–C7, the affine commutator forces a center of the proper motion to
be a center of the Killing motion. All vectors and operators may be complex. -/
theorem common_center {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H A : V →ₗ[K] V) (m : K) (p v y : V)
    (rotation : ∀ z, H (A z) - A (H z) = m • A z)
    (translation : H v - A p = m • v) (center : H y = p)
    (injective : Function.Injective (H - m • (LinearMap.id : V →ₗ[K] V))) : A y = v := by
  apply injective
  change H (A y) - m • A y = H v - m • v
  have h := rotation y
  rw [center] at h
  abel_nf at h translation ⊢
  linear_combination (norm := abel) h - translation

/-- Displacement is independent of replacing a proper lift by a Killing multiple. -/
theorem center_of_changed_lift {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H A : V →ₗ[K] V) (t : K) {y z p v : V} (proper : H y = p) (killing : A y = v)
    (lift : (H+t • A) z = p+t • v) (injective : Function.Injective (H+t • A)) : z = y := by
  apply injective
  simpa [proper, killing] using lift

end Ericksen.AppendixJ
