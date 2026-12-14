import AppendixJ.SweepHorner

namespace Ericksen.AppendixJ.Sweep
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {n : ℕ} {R : Type} [CommRing R] [IsDomain R]

/-- The diagonal products telescope. Cancellation takes place in the
domain of polynomials, before evaluation at a particular spectrum. -/
theorem triangular (M L : Matrix (Fin n) (Fin n) R) (d : Fin (n+1) → R)
    (first : d 0 = 1) (nz : ∀ i : Fin n, d i.castSucc ≠ 0)
    (low : L.BlockTriangular OrderDual.toDual)
    (diag : ∀ i : Fin n, L i i = d i.castSucc)
    (up : ∀ i j : Fin n, j ≤ i → (L*M) i j = if j = i then d i.succ else 0) :
    M.det = d (Fin.last n) := by
  have k : (L*M).BlockTriangular id := by
    intro i j h
    exact (up i j (le_of_lt h)).trans (if_neg (ne_of_lt h))
  have l : L.det = ∏ i : Fin n, d i.castSucc := by
    rw [det_of_lowerTriangular L low]
    exact Finset.prod_congr rfl fun i _ => diag i
  have t : (L*M).det = ∏ i : Fin n, d i.succ := by
    rw [det_of_upperTriangular k]
    exact Finset.prod_congr rfl fun i _ => (up i i le_rfl).trans (if_pos rfl)
  have h := Fin.prod_univ_castSucc d
  rw [Fin.prod_univ_succ,first,one_mul,← t,← l,det_mul] at h
  exact mul_left_cancel₀ (show L.det ≠ 0 by
    rw [l]; exact Finset.prod_ne_zero_iff.mpr fun i _ => nz i) h

omit [IsDomain R] in
theorem map_value {S : Type} [CommRing S] (f : R →+* S) (x : R) (p : Coeff) :
    f (value x p) = value (f x) p := by
  induction p with
  | nil => simp [value]
  | cons a p ih => rw [value,value,map_add,map_mul,map_intCast,ih]

theorem value_nonzero (p : Coeff) (n : value (2:ℤ) p ≠ 0) :
    value (X : Polynomial ℤ) p ≠ 0 := by
  intro h
  have e := congrArg (evalRingHom (2:ℤ)) h
  rw [map_zero,map_value,coe_evalRingHom,eval_X] at e
  exact n e

end
end Ericksen.AppendixJ.Sweep
