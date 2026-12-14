import AppendixJ.ScaleBracket

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P}
variable {B : Matrix (Fin 17) (Fin 3) P} {φ : P →ₐ[ℂ] K} {F : CurveFrame K}

theorem closed_jacobi_transfer {s u : ℂ} (R : BracketReadings B φ F)
    (hit : Z ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y))) :
    ∀ k, jacobiCycle F 0 1 2 k = 0 := by
  intro k
  rw [← jacobi_to_curve R]
  exact punctured_equation φ.toRingHom hit off _ (fun y z n => jacobi_row_eval y B (co y z n) k)

theorem closed_flat_transfer (R : BracketReadings B φ F)
    (hit : Z ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0) (w : Fin 3 → ℂ)
    (flat : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialFlat y (B.map (eval y)) w) :
    CurveSix F (curveKoszul F w) := by
  have row (i j k l) (h : ∀ y ∈ zeroLocus Z, y ≠ 0 →
      spatialCurvature y (B.map (eval y)) w i j k l = 0) :
      curveR F (curveKoszul F w) i j k l = 0 := by
    rw [← curvature_to_curve R]
    exact punctured_equation φ.toRingHom hit off _ (fun y z n =>
      (curvature_row_eval y B w i j k l).trans (h y z n))
  exact ⟨row _ _ _ _ (fun y z n => (flat y z n).1),
    row _ _ _ _ (fun y z n => (flat y z n).2.1),
    row _ _ _ _ (fun y z n => (flat y z n).2.2.1),
    row _ _ _ _ (fun y z n => (flat y z n).2.2.2.1),
    row _ _ _ _ (fun y z n => (flat y z n).2.2.2.2.1),
    row _ _ _ _ (fun y z n => (flat y z n).2.2.2.2.2)⟩

/-- The moving equations are consequences of the very same pointwise
coframe used for the stationary and constant alternatives. -/
theorem closed_coframe_transfer {Y : Type*} {m : ℕ} {S : ScaleAtlas K Y m}
    {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} {s u : ℂ}
    (G : CurveRealization S A h) (R : BracketReadings B φ G.F)
    (hit : Z ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y))) :
    MovingEquations s u G :=
  ⟨closed_jacobi_transfer R hit off co,
    closed_flat_transfer R hit off _ (fun y z n => (co y z n).first),
    closed_flat_transfer R hit off _ (fun y z n => (co y z n).second)⟩

end Ericksen.AppendixJ
