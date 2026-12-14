import AppendixJ.BalanceCharacters
import AppendixJ.JetTangent

namespace Ericksen.AppendixJ.Balance
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 2400

local notation "M" => Matrix (Fin 14) (Fin 14)
local notation "R" => Fin 14 → Fin 56
local notation "K" => Fin 14 ⊕ Fin 3 ≃ Fin 17
open Jet
attribute [local irreducible] matrixAt rows heisenbergMinor

/-- Clearing denominators and separating signs does not require
division by a pivot encountered in determinant evaluation. -/
theorem clear_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (r c : Fin n → ℂ)
    (e : ∀ i j, (d i : ℂ) * (c j * A i j) = r i * (B i j : ℂ)) :
    ((∏ i, d i : ℝ) : ℂ) * ((∏ j, c j) * A.det) = (∏ i, r i) * (B.det : ℂ) := by
  have q : Matrix.of (fun i j => (d i : ℂ) * (Matrix.of fun i j => c j * A i j) i j) =
      Matrix.of (fun i j => r i * (Complex.ofRealHom.mapMatrix B) i j) := by
    ext i j : 2
    exact e i j
  have base : (B.det : ℂ) = (Complex.ofRealHom.mapMatrix B).det :=
    (Complex.ofRealHom_eq_coe B.det).symm.trans (RingHom.map_det Complex.ofRealHom B)
  rw [Complex.ofReal_prod,base,← Matrix.det_mul_column r (Complex.ofRealHom.mapMatrix B),
    ← Matrix.det_mul_row c A,← Matrix.det_mul_column (fun i => (d i : ℂ)) _]
  exact congrArg Matrix.det q

def Entries (s u : ℝ) (v w : ℂ) (r : R) (c : K) (rS cS : Fin 14 → ℂ)
    (d : Fin 14 → ℝ) (B : M ℝ) : Prop :=
  ∀ i j : Fin 14, (d i : ℂ) * (cS j *
    matrixAt (ascending s u) (heisenbergState v w) (r i) (c (.inl j))) =
    rS i * (B i j : ℂ)

theorem transport_det {s u : ℝ} {v w : ℂ} {r : R} {c : K} {d : Fin 14 → ℝ} {B : M ℝ}
    {rS cS : Fin 14 → ℂ} (e : Entries s u v w r c rS cS d B) :
    ((∏ i, d i : ℝ) : ℂ) * ((∏ j : Fin 14, cS j) *
      heisenbergMinor (rows (ascending s u)) (heisenbergState v w) r c) =
      (∏ i, rS i) * (B.det : ℂ) := by
  rw [← matrix_minor]
  exact clear_det ((matrixAt (ascending s u) (heisenbergState v w)).submatrix r
    (fun j => c (.inl j))) B d rS cS e

end
end Ericksen.AppendixJ.Balance
