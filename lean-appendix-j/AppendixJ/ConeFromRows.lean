import AppendixJ.MinimalComponents

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 190000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Data needed only on a putative oversized component. The selected
family is allowed to be strictly smaller than that component. -/
structure ComponentRows (I : Ideal P) [I.IsPrime] {s u : ℝ}
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1) where
  Z : Ideal P
  prime : Z.IsPrime
  B : Matrix (Fin 17) (Fin 3) P
  M : ComponentFields I B
  L : letI := prime; PolynomialFamily Z B
  sub : I ≤ Z
  C : CircuitReadings M ![(s : ℂ),1,(u : ℂ)]
  co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y))
  x : Fin 17 → ℂ
  hit : x ∈ zeroLocus Z
  nz : x ≠ 0
  center : OrderedMinor ((M.frame (descending_ruler hs hu lo) C).change true) u s
  rows : (M.frame (descending_ruler hs hu lo) C).localRows

theorem ComponentRows.bound {I : Ideal P} [I.IsPrime] {s u : ℝ}
    {hs : 1 < s} {hu : 0 < u} {lo : u < 1} (H : ComponentRows I hs hu lo) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  letI := H.prime
  exact H.L.dimension_from_rows H.M H.sub hs hu lo H.C H.co H.hit H.nz H.center H.rows

/-- The component argument controls the full quotient, even when
the ideal defining the cone is neither prime nor radical. -/
theorem cone_dimension_from_rows (W : Ideal P) {s u : ℝ}
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (inputs : ∀ I, ∀ h : I ∈ W.minimalPrimes, 3 < Algebra.trdeg ℂ (P ⧸ I) →
      letI := h.1.1; Nonempty (ComponentRows I hs hu lo)) :
    Algebra.trdeg ℂ (P ⧸ W) ≤ 3 := by
  apply trdeg_from_minimal
  intro I prime
  haveI := prime.1.1
  by_contra! large
  obtain ⟨H⟩ := inputs I prime large
  exact (not_le_of_gt large) H.bound

end Ericksen.AppendixJ
