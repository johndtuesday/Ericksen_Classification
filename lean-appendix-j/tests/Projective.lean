import AppendixJ.ProjectiveCurve
open Ericksen.AppendixJ MvPolynomial

variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} {t : O}
  {δ : Derivation ℂ K K} {r : K →ₗ[ℂ] ℂ}

/-- A pole has order minus one, with the same convention as the scale section. -/
example (H : LogTests t δ r) : H.index (t : K)⁻¹ = -1 := by
  have nz : (t : K) ≠ 0 := fun e => H.parameter.nz (Subtype.ext e)
  apply (show Function.Injective (Int.cast : ℤ → ℂ) from Int.cast_injective)
  rw [← H.cast_index,logValue_inv δ r nz,H.simple,Int.cast_neg,Int.cast_one]

/-- A nonzero scalar, even in a chart with a different pivot, is a unit. -/
example {Z : Ideal (MvPolynomial (Fin 17) ℂ)} (G : GenericSlice K Z)
    (y : ProjectiveReading Z) (c : ℂ) (nz : c ≠ 0) :
    IsUnit (⟨algebraMap ℂ K c,G.scalar_regular c y⟩ : G.ring y.q y.x) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,G.scalar_regular c⁻¹ y⟩,Subtype.ext ?_⟩
  change algebraMap ℂ K c * algebraMap ℂ K c⁻¹ = 1
  rw [← map_mul,mul_inv_cancel₀ nz,map_one]

example (q : Fin 17) (large : 9 ≤ q.val) : cylinderWeight q ≠ 1 :=
  fun h => (Nat.not_lt.mpr large) (bracket_index q h)
