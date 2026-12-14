import AppendixJ.JacobianAtPoint
import AppendixJ.HeisenbergCenters

attribute [local irreducible] Ericksen.AppendixJ.jacobianBlockValue

namespace Ericksen.AppendixJ
open MvPolynomial

/-- The row and column orders are zero based and follow tangent.py. Each
column equivalence includes the three columns outside the selected minor. -/
def heisenbergOrdinaryRows : Fin 14 → Fin 56 :=
  ![17,46,10,32,22,11,36,55,52,47,18,44,39,29]

def heisenbergProgressionRows : Fin 14 → Fin 56 :=
  ![0,3,6,11,14,17,22,25,28,36,39,44,45,48]

noncomputable def heisenbergOrdinaryColumns : Fin 14 ⊕ Fin 3 ≃ Fin 17 :=
  Equiv.ofBijective (Sum.elim ![1,4,7,11,0,10,2,3,12,16,5,15,14,8] ![6,9,13]) (by decide)

noncomputable def heisenbergProgressionColumns : Fin 14 ⊕ Fin 3 ≃ Fin 17 :=
  Equiv.ofBijective (Sum.elim ![0,1,2,3,4,5,6,7,10,11,12,13,15,16] ![8,9,14]) (by decide)

/-- The selected determinant of the actual polynomial Jacobian at a point. -/
noncomputable def heisenbergMinor (p : Fin 56 → MvPolynomial (Fin 17) ℂ)
    (b : Fin 17 → ℂ) (rows : Fin 14 → Fin 56) (cols : Fin 14 ⊕ Fin 3 ≃ Fin 17) : ℂ :=
  jacobianBlockValue cols b (fun i => p (rows i))

/-- Apply a selected minor to any prime component of the seventeen-slot
coordinate ring. Only the fourteen chosen equations need to belong to it. -/
theorem selected_minor_trdeg (P : Ideal (MvPolynomial (Fin 17) ℂ)) [P.IsPrime]
    (b : Fin 17 → ℂ) (point : P ≤ RingHom.ker (eval b))
    (p : Fin 56 → MvPolynomial (Fin 17) ℂ) (rows : Fin 14 → Fin 56)
    (cols : Fin 14 ⊕ Fin 3 ≃ Fin 17) (necessary : ∀ i, p (rows i) ∈ P)
    (minor : heisenbergMinor p b rows cols ≠ 0) :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ P) ≤ 3 := by
  unfold heisenbergMinor at minor
  have h := component_trdeg_of_point_minor cols P b point (fun i => p (rows i)) necessary minor
  simpa only [Nat.cast_ofNat] using h

/-- Nonzero parity factors and denominator clearing on rows and columns
preserve whether a selected minor vanishes. -/
theorem rescaled_minor_ne_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (r c : Fin n → ℂ) (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    (Matrix.diagonal r * A * Matrix.diagonal c).det ≠ 0 ↔ A.det ≠ 0 := by
  simp [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ne_zero_iff, hr, hc]

/-- The five spectral factors removed in the determinant replay are units.
Its remaining exceptional divisor is exactly the geometric progression. -/
theorem heisenberg_chamber {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (u1 : 1 < u) :
    let h := (s-1)/(u-1)
    h < 0 ∧ h-1 ≠ 0 ∧ u ≠ 0 ∧ u-1 ≠ 0 ∧ 1+h*(u-1) = s ∧
      (h*u+1 = 0 ↔ s*u = 1) ∧ 1/s-1 > 0 := by
  dsimp
  have nz : u-1 ≠ 0 := by linarith
  have hneg : (s-1)/(u-1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  refine ⟨hneg,by linarith,by linarith,nz,?_,?_,by
    have := one_lt_one_div s0 s1
    linarith⟩
  · field_simp [nz]
  · constructor <;> intro h <;> field_simp [nz] at * <;> linarith

/-- Exhaust the normalized centers at an ordered positive spectrum. -/
theorem four_center_count {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (u1 : 1 < u) :
    Nat.card {c : ℂ × ℂ // jointNullCenter s u ![1,c.1,c.2]} = 4 := by
  let h := (s-1)/(u-1)
  have hu : u-1 ≠ 0 := by linarith
  have neg : h < 0 := (heisenberg_chamber s0 s1 u1).1
  have ratio : s-1 = h*(u-1) := by dsimp [h]; field_simp
  have f := centerSigns (s := (s : ℂ)) (u := (u : ℂ)) (h := (h : ℂ))
    (by exact_mod_cast (ne_of_gt u1)) (by exact_mod_cast ratio)
    (by exact_mod_cast neg.ne) (by exact_mod_cast (show h ≠ 1 by linarith))
  simpa using (Nat.card_congr f).symm

/-- The positive real metric rules out a nonzero real representative of a joint null center. -/
theorem no_real_joint_center (b : Fin 3 → ℝ) (nz : b ≠ 0) {s u : ℂ} :
    ¬ jointNullCenter s u (fun i => (b i : ℂ)) := by
  intro h
  have hc : (b 0 : ℂ)^2 + (b 1 : ℂ)^2 + (b 2 : ℂ)^2 = 0 := h.1
  have sum : b 0^2+b 1^2+b 2^2=0 := by exact_mod_cast hc
  apply nz
  funext i
  have z (j : Fin 3) (e : (b j)^2 = 0) := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp e
  fin_cases i
  · apply z 0; linarith [sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]
  · apply z 1; linarith [sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]
  · apply z 2; linarith [sq_nonneg (b 0),sq_nonneg (b 1),sq_nonneg (b 2)]

end Ericksen.AppendixJ
