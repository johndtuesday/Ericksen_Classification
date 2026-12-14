import AppendixJ.PivotDifferentials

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

variable [Algebra ℂ K] [Algebra E K] [Algebra ℂ E] [IsScalarTower ℂ E K]
  (t : Fin m → E) (Δ : Fin m → Derivation ℂ K K)
  (ht : ∀ i, t i ≠ 0) (log : LogarithmicCoordinates C t Δ)

variable {T : Type} [CommRing T] [Algebra T K]
include ht log

omit [Algebra ℂ E] [IsScalarTower ℂ E K] in
theorem pivot_ratio_mem (p j : J) :
    differentialRow Δ (algebraMap E K (chartRatio t p j)) ∈
      Submodule.span T (Set.range (pivotBasis C t p)) := by
  by_cases e : j = p
  · rw [e,chartRatio_self ht,map_one]
    have eq : differentialRow Δ 1 = 0 := by funext i; simp [differentialRow]
    rw [eq]; exact Submodule.zero_mem _
  have mem (i : I) : pivotBasis C t p i ∈ Submodule.span T (Set.range (pivotBasis C t p)) :=
    Submodule.subset_span (Set.mem_range_self i)
  cases j using Fin.cases with
  | succ i =>
    have h := mem i
    rwa [pivotBasis_row C t Δ ht log,if_neg e] at h
  | zero =>
    cases p using Fin.cases with
    | zero => exact (e rfl).elim
    | succ i =>
      have h := mem i
      rwa [pivotBasis_row C t Δ ht log,if_pos rfl,Submodule.neg_mem_iff] at h

theorem pivot_base_span (p : J)
    (lift : ∀ a ∈ chartBase t p, ∃ c : T, algebraMap T K c = algebraMap E K a)
    {a : E} (ha : a ∈ chartBase t p) :
    differentialRow Δ (algebraMap E K a) ∈ Submodule.span T (Set.range (pivotBasis C t p)) := by
  let N := Submodule.span T (Set.range (pivotBasis C t p))
  have mul (x : E) (hx : x ∈ chartBase t p) {v : W} (hv : v ∈ N) :
      algebraMap E K x • v ∈ N := by
    obtain ⟨c,hc⟩ := lift x hx
    rw [← hc,show algebraMap T K c • v = c • v by funext i; exact (Algebra.smul_def c _).symm]
    exact N.smul_mem _ hv
  unfold chartBase at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact pivot_ratio_mem C t Δ ht log p _
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply]
    have e : differentialRow Δ (algebraMap ℂ K c) = 0 := by
      funext i; exact (Δ i).map_algebraMap c
    rw [e]; exact N.zero_mem
  | add x y _ _ hx hy =>
    have e : differentialRow Δ (algebraMap E K (x+y)) =
        differentialRow Δ (algebraMap E K x) + differentialRow Δ (algebraMap E K y) := by
      funext i; simp [differentialRow]
    rw [e]; exact N.add_mem hx hy
  | mul x y ex ey hx hy =>
    rw [map_mul,differentialRow_mul]
    exact N.add_mem (mul _ ex hy) (mul _ ey hx)

end Ericksen.AppendixJ
