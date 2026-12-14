import AppendixJ.MinimalPuncture
import AppendixJ.ScaleComponent
import AppendixJ.FrameMinorIdeal

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1400000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {ι m n : Type} {D : ι → Derivation ℂ P P} {Z : Ideal P}

/-- A single evaluation kills a determinantal ideal exactly when all its
generating minors of that order vanish. -/
theorem minors_at_point {R : Type} [CommRing R] (φ : R →+* ℂ)
    (A : Matrix m n R) (k : ℕ) :
    minorIdeal A k ≤ RingHom.ker φ ↔
      ∀ (r : Fin k → m) (c : Fin k → n), ((A.map φ).submatrix r c).det = 0 := by
  constructor
  · intro h r c
    exact (φ.map_det _).symm.trans (RingHom.mem_ker.mp (h (selected_minor_mem A r c)))
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨r,c,rfl⟩
    exact RingHom.mem_ker.mpr ((φ.map_det _).trans (h r c))

/-- Minimality tests vanishing of the *whole* ideal. No individual minor
is assumed to stay nonzero along an orbit. -/
theorem MinimalPuncture.point_test (M : MinimalPuncture D Z)
    {J : Ideal (P ⧸ Z)} (inv : PreservesEquations M.stable.induced J)
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (χ : (P ⧸ Z) →ₐ[ℂ] ℂ) (ev : ∀ f, χ (Ideal.Quotient.mkₐ ℂ Z f) = eval x f) :
    J ≤ RingHom.ker χ.toRingHom ↔ J = ⊥ := by
  refine ⟨fun h => M.vanishing inv hx nx ?_,fun h => h ▸ bot_le⟩
  intro f hf
  rw [← ev]
  exact RingHom.mem_ker.mp (h hf)

theorem MinimalPuncture.minor_test (M : MinimalPuncture D Z)
    (A : Matrix m n P) (k : ℕ)
    (inv : PreservesEquations M.stable.induced (minorIdeal (A.map (Ideal.Quotient.mkₐ ℂ Z)) k))
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) :
    (∀ (r : Fin k → m) (c : Fin k → n), ((A.map (eval x)).submatrix r c).det = 0) ↔
      minorIdeal (A.map (Ideal.Quotient.mkₐ ℂ Z)) k = ⊥ := by
  obtain ⟨χ,ev⟩ := chart_evaluation Z x hx
  have eq : (A.map (Ideal.Quotient.mkₐ ℂ Z)).map χ.toRingHom = A.map (eval x) := by
    ext i j
    exact ev _
  rw [← M.point_test inv hx nx χ ev,minors_at_point,eq]

variable [Fintype m] [Fintype n]

/-- Compare any two nonzero states, including those lying on distinct
bracket charts, by the same list of vanishing orders. -/
theorem MinimalPuncture.rank_constant (M : MinimalPuncture D Z) (A : Matrix m n P)
    (inv : ∀ k, PreservesEquations M.stable.induced (minorIdeal (A.map (Ideal.Quotient.mkₐ ℂ Z)) k))
    {x y : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) :
    (A.map (eval x)).rank = (A.map (eval y)).rank :=
  rank_eq_of_minor_orders _ _ fun k =>
    (M.minor_test A k (inv k) hx nx).trans (M.minor_test A k (inv k) hy ny).symm

end Ericksen.AppendixJ
