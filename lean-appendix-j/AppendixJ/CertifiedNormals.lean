import AppendixJ.RelativeSection
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Ericksen.AppendixJ
open MvPolynomial Set Filter
open scoped Topology

/-- A certificate on the central transverse fibre. Each power lies in the ideal
of the rows and the earlier linear readings. Each such assertion is an input
to this stage; the multipliers can later be replayed in Lean. -/
def PowerWitness {K : Type*} [Field K] {n m : ℕ}
    (rows : Set (MvPolynomial (Fin n) K)) (readings : Fin m → MvPolynomial (Fin n) K)
    (powers : Fin m → ℕ) : Prop :=
  ∀ j, readings j ^ powers j ∈ Ideal.span (rows ∪ readings '' {i | i < j})

theorem readings_vanish {K : Type*} [Field K] {n m : ℕ}
    {rows : Set (MvPolynomial (Fin n) K)} {readings : Fin m → MvPolynomial (Fin n) K}
    {powers : Fin m → ℕ} (cert : PowerWitness rows readings powers)
    (y : Fin n → K) (hy : ∀ p ∈ rows, eval y p = 0) :
    ∀ j, eval y (readings j) = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have inc : Ideal.span (rows ∪ readings '' {i | i < j}) ≤
        RingHom.ker (eval y) := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases hp with old | ⟨i, hi, rfl⟩
      · exact hy p old
      · exact ih i hi
    have zero : eval y (readings j) ^ powers j = 0 := by
      simpa only [← map_pow] using (show eval y (readings j ^ powers j) = 0 from inc (cert j))
    by_contra h
    exact pow_ne_zero _ h zero

/-- Six free normal readings in the order z13, z9, z6, z11, z7, z15 on the
ordinary cylinder chart of J.7.2. -/
noncomputable def ordinaryReadings (a : ℂ) : Fin 6 → MvPolynomial (Fin 6) ℂ :=
  ![X 0, X 1, X 2, X 3 + C (1 / (2*a)) * X 5,
    X 4 - C (1 / (2*a)) * X 5, X 5]

theorem ordinaryReadings_separate (a : ℂ) (y : Fin 6 → ℂ)
    (hy : ∀ i, eval y (ordinaryReadings a i) = 0) : y = 0 := by
  have last : y 5 = 0 := by simpa [ordinaryReadings] using hy 5
  funext i
  have eig := hy i
  fin_cases i <;> simp_all [ordinaryReadings]

/-- J.7.2 after the two cuts and the implicit normal graph. The six square
memberships are certificate inputs; the conclusion is uniform in moving mixing. -/
theorem ordinary_cylinder_normal_isolation {m : ℕ} (a : ℂ)
    (rows : Fin m → MvPolynomial (Fin 6) ℂ)
    (cert : PowerWitness (range rows) (ordinaryReadings a) (fun _ => 2))
    (Q R : ℂ → (Fin 6 → ℂ) → (Fin m → ℂ)) (S : Set (ℂ × (Fin 6 → ℂ))) (C : ℝ)
    (central : ∀ y i, Q a y i = eval y (rows i))
    (regular : ∀ v ∈ Metric.sphere (0 : Fin 6 → ℂ) 1, ContinuousAt (Function.uncurry Q) (a, v))
    (quadratic : ∀ α (t : ℝ) v, Q α (t • v) = t ^ 2 • Q α v)
    (remainder : ∀ᶠ z : ℂ × (Fin 6 → ℂ) in 𝓝 (a, 0), z ∈ S →
      ‖R z.1 z.2 - Q z.1 z.2‖ ≤ C * ‖z.2‖ ^ 3) :
    ∀ᶠ z : ℂ × (Fin 6 → ℂ) in 𝓝 (a, 0), z ∈ S → R z.1 z.2 = 0 → z.2 = 0 := by
  apply relative_normal_isolation a Q R S C regular quadratic _ remainder
  intro y h
  apply ordinaryReadings_separate a y
  apply readings_vanish cert
  rintro p ⟨i, rfl⟩
  rw [← central, h]
  rfl

end Ericksen.AppendixJ
