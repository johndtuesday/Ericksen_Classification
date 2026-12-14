import AppendixJ.CurveConnection
import AppendixJ.CurveLocal

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {F : CurveFrame K}
variable {D : CurveOrders K X} {L : CurveLines D}

/-- The same Koszul convention as in the seventeen-slot coframe.
The output index is the matrix row. -/
noncomputable def curveKoszul (F : CurveFrame K) (d : Fin 3 → ℂ) (i : Fin 3) :
    Matrix (Fin 3) (Fin 3) K := fun k j =>
  let w := algebraMap ℂ K
  w ((2*d k)⁻¹) * (w (d k)*F.b i j k - w (d i)*F.b j k i + w (d j)*F.b k i j)

theorem curve_koszul_row (F : CurveFrame K) {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (i j k : Fin 3) :
    2 * algebraMap ℂ K (d k) * curveKoszul F d i k j =
    algebraMap ℂ K (d k)*F.b i j k - algebraMap ℂ K (d i)*F.b j k i +
      algebraMap ℂ K (d j)*F.b k i j := by
  have n := complex_scalar_ne (K := K) (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hd k))
  unfold curveKoszul
  simp only [map_inv₀,map_mul,map_ofNat] at n ⊢
  rw [← mul_assoc,mul_inv_cancel₀ n,one_mul]

theorem curve_koszul_skew (F : CurveFrame K) {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (i) : RulerSkew (fun n => algebraMap ℂ K (d n)) (curveKoszul F d i) := by
  intro j k
  have n := complex_scalar_ne (K := K) (by norm_num : (2 : ℂ) ≠ 0)
  rw [map_ofNat] at n
  apply mul_left_cancel₀ n
  rw [mul_zero,mul_add,← mul_assoc,← mul_assoc,curve_koszul_row F hd,
    curve_koszul_row F hd,F.skew i k j,F.skew k j i,F.skew j i k]
  ring

theorem curve_koszul_torsion (F : CurveFrame K) {d : Fin 3 → ℂ} (hd : ∀ i, d i ≠ 0)
    (i j k) : curveKoszul F d i k j - curveKoszul F d j k i = F.b i j k := by
  have n := complex_scalar_ne (K := K) (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hd k))
  rw [map_mul,map_ofNat] at n
  apply mul_left_cancel₀ n
  rw [mul_sub,curve_koszul_row F hd,curve_koszul_row F hd,
    F.skew j i k,F.skew i k j,F.skew k j i]
  ring

theorem curve_koszul_regular (sp : RegularSpatial L F) (d : Fin 3 → ℂ) :
    RegularConnection D L.scaleFrame (curveKoszul F d) := by
  intro x i k j
  let O := D.regular x
  unfold curveKoszul
  rw [mul_left_comm,mul_add,mul_sub]
  apply O.mul_mem (D.constant x _)
  apply O.add_mem
  · apply O.sub_mem
    · rw [mul_left_comm]
      exact O.mul_mem (D.constant x _) (sp.bracket x i j k)
    · rw [mul_left_comm]
      exact O.mul_mem (D.constant x _) (sp.bracket x j k i)
  · rw [mul_left_comm]
    exact O.mul_mem (D.constant x _) (sp.bracket x k i j)

end Ericksen.AppendixJ
