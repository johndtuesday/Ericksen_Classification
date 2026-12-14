import AppendixJ.SweepTriangular
import AppendixJ.SweepChecks0
import AppendixJ.SweepChecks3
import AppendixJ.SweepChecks4
import AppendixJ.SweepChecks9
import AppendixJ.SweepChecks12
import AppendixJ.SweepChecks13

namespace Ericksen.AppendixJ.Sweep
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

theorem checks (i : Fin 14) : verifiedAt i := by
  fin_cases i
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13

theorem nonzero : ∀ i : Fin 14, value (2:ℤ) (pivots i.castSucc) ≠ 0 := by
  decide +kernel

theorem lower_triangle : ∀ i j : Fin 14, i < j → multipliers i j = [] := by
  decide +kernel

theorem diagonal : ∀ i : Fin 14, multipliers i i = pivots i.castSucc := by
  decide +kernel

def array {R : Type} [CommRing R] (x : R) : Matrix (Fin 14) (Fin 14) R :=
  Matrix.of fun i j => value x (column j i)

def rowMap {R : Type} [CommRing R] (x : R) : Matrix (Fin 14) (Fin 14) R :=
  Matrix.of fun i j => value x (multipliers i j)

theorem product_entries {R : Type} [CommRing R] (x : R) (i j : Fin 14) (h : j ≤ i) :
    (rowMap x * array x) i j = if j = i then value x (pivots i.succ) else 0 := by
  have k := agrees_value x _ _ (checks i j h)
  rw [dot_value,target] at k
  rw [Matrix.mul_apply]
  change (∑ l, value x (multipliers i l) * value x (column j l)) = _
  rw [k]
  split <;> rfl

/-- Determinant over the integral polynomial ring. A single evaluation
at 2 is used only to show the multiplier has nonzero determinant. -/
theorem whole :
    (array (X : Polynomial ℤ)).det = value X (pivots (Fin.last 14)) := by
  apply triangular _ (rowMap X) (fun i => value X (pivots i))
  · change value (X : Polynomial ℤ) [1] = 1
    simp [value]
  · exact fun i => value_nonzero _ (nonzero i)
  · intro i j h
    change value (X : Polynomial ℤ) (multipliers i j) = 0
    rw [lower_triangle i j h]
    rfl
  · intro i
    exact congrArg (value X) (diagonal i)
  · exact product_entries _

theorem map_array (φ : Polynomial ℤ →+* ℝ) :
    φ.mapMatrix (array (X : Polynomial ℤ)) = array (φ X) := by
  ext i j
  exact map_value φ X (column j i)

attribute [local irreducible] array pivots in
theorem map_whole (φ : Polynomial ℤ →+* ℝ) :
    (array (φ X)).det = value (φ X) (pivots (Fin.last 14)) := by
  rw [← map_array,← RingHom.map_det,whole,map_value]

theorem specialize (u : ℝ) :
    (array u).det = value u (pivots (Fin.last 14)) := by
  let φ : Polynomial ℤ →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) u
  have x : φ X = u := by simp [φ]
  exact x ▸ map_whole φ

end
end Ericksen.AppendixJ.Sweep
