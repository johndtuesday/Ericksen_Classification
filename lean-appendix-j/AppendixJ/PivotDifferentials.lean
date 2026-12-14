import AppendixJ.PivotOrientation

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {K E X : Type} [Field K] [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable {S : ScaleAtlas K X m} (C : ScaleCharts S)

variable [Algebra ℂ K] [Algebra E K]
  (t : Fin m → E) (Δ : Fin m → Derivation ℂ K K)
  (ht : ∀ i, t i ≠ 0) (log : LogarithmicCoordinates C t Δ)

/-- The sign in the pivot row fixes the orientation on changing
charts. The other rows are ordinary coordinate differentials. -/
noncomputable def pivotBasis (p : J) : Sq :=
  Matrix.of fun i : I =>
    algebraMap E K (chartRatio t p (Equiv.swap p 0 i.succ)) • pivotMatrix C p i

include ht

omit [Algebra ℂ K] in
theorem pivotBasis_det (p : J) :
    (pivotBasis C t p).det = algebraMap E K (overlapProduct t p p) * C.logVolume := by
  let u := fun i : I => algebraMap E K (chartRatio t p (Equiv.swap p 0 i.succ))
  rw [show pivotBasis C t p = Matrix.of (fun i j => u i * pivotMatrix C p i j) from rfl,
    det_mul_column,pivotMatrix_det,← pivot_product ht,map_prod]

include log

omit ht in
theorem torus_differential (j : J) (k : I) :
    Δ k (algebraMap E K (torusCoordinate t j)) =
      (C.γ 0 - C.γ j) k * algebraMap E K (torusCoordinate t j) := by
  cases j using Fin.cases with
  | zero => simp [torusCoordinate]
  | succ i => exact (log i k).symm

theorem ratio_differential (p j : J) :
    differentialRow Δ (algebraMap E K (chartRatio t p j)) =
      algebraMap E K (chartRatio t p j) • (C.γ p - C.γ j) := by
  funext k
  let u := algebraMap E K (torusCoordinate t p)
  have nz : u ≠ 0 := (map_ne_zero_iff _ (algebraMap E K).injective).mpr (torusCoordinate_nonzero ht p)
  have e : algebraMap E K (chartRatio t p j) * u = algebraMap E K (torusCoordinate t j) := by
    unfold u
    rw [← map_mul,chartRatio,div_mul_cancel₀ _ (torusCoordinate_nonzero ht p)]
  have h := congrArg (Δ k) e
  rw [(Δ k).leibniz,torus_differential C t Δ log j k,← e] at h
  have hu : Δ k u = (C.γ 0 - C.γ p) k * u := torus_differential C t Δ log p k
  rw [hu] at h
  apply mul_left_cancel₀ nz
  simp only [differentialRow,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h ⊢
  linear_combination h

theorem pivotBasis_row (p : J) (i : I) :
    pivotBasis C t p i =
      if i.succ = p then -differentialRow Δ (algebraMap E K (chartRatio t p 0))
      else differentialRow Δ (algebraMap E K (chartRatio t p i.succ)) := by
  change algebraMap E K (chartRatio t p (Equiv.swap p 0 i.succ)) •
    (if i.succ = p then C.γ 0 - C.γ p else C.γ p - C.γ i.succ) = _
  by_cases e : i.succ = p
  · rw [if_pos e,if_pos e,e,Equiv.swap_apply_left,ratio_differential C t Δ ht log,← smul_neg,neg_sub]
  rw [if_neg e,if_neg e,Equiv.swap_apply_of_ne_of_ne e (Fin.succ_ne_zero _),
    ratio_differential C t Δ ht log]

end Ericksen.AppendixJ
