import AppendixJ.ThirdRanks
import AppendixJ.PivotSolve

namespace Ericksen.AppendixJ.Sweep
open Pivot
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- These are the only nonzero squared values outside the chart. -/
def rankLoss (s u b : ℂ) := b = -Third.rankValue s u ∨ b = Third.rankValue s u

theorem chart_iff {s u a : ℂ} (spec : Angle.Simple s u) (nz : a ≠ 0) :
    Chart s u a ↔ ¬ rankLoss s u (a^2) := by
  have n := sub_ne_zero.mpr spec.su
  have p : (s-u)*(ratio s u*a^2+1) = s*(u-1)*a^2+(s-u) := by
    rw [ratio,gap]
    field_simp [n]
  have m : (s-u)*(ratio s u*a^2-1) = s*(u-1)*a^2-(s-u) := by
    rw [ratio,gap]
    field_simp [n]
  rw [rankLoss,← Third.plus_iff spec,← Third.minus_iff spec,← p,← m]
  exact ⟨fun c => not_or.mpr ⟨mul_ne_zero n c.plus,mul_ne_zero n c.minus⟩,
    fun h => ⟨spec,nz,right_ne_zero_of_mul (not_or.mp h).1,
      right_ne_zero_of_mul (not_or.mp h).2⟩⟩

open Polynomial in
def pair (s u : ℂ) : Polynomial ℂ :=
  (X - C (-Third.rankValue s u)) * (X - C (Third.rankValue s u))

theorem pair_degree (s u : ℂ) : (pair s u).natDegree = 2 := by
  rw [pair,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _),Polynomial.natDegree_X_sub_C,Polynomial.natDegree_X_sub_C]

theorem pair_ne (s u : ℂ) : pair s u ≠ 0 :=
  mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

theorem roots (s u b : ℂ) : (pair s u).eval b = 0 ↔ rankLoss s u b := by
  simp only [pair,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,
    mul_eq_zero,sub_eq_zero,rankLoss]

def possible (s u : ℂ) : Finset (Option ℂ) := exceptionalAngles (pair s u)

theorem member (s u a : ℂ) :
    some a ∈ possible s u ↔ a = 0 ∨ rankLoss s u (a^2) := by
  rw [possible,mem_exceptionalAngles _ (pair_ne _ _),roots]

theorem count (s u : ℂ) : (possible s u).card ≤ 6 := by
  simpa only [pair_degree] using exceptionalAngles_card (pair s u)

end
end Ericksen.AppendixJ.Sweep
