import AppendixJ.PlusRepair

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot
noncomputable section
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 210000

variable {s u : ℝ} {a : ℂ}

theorem repaired_terms (c : Domain s u a) (loss : r s u a = -1) (data : Trace s u a) (i : Fin 17) :
    X i - bind₁ (X ∘ collisionSlots.free) (tangent s u a i) ∈ enlarged s u a := by
  let K := enlarged s u a
  let q := Ideal.Quotient.mk K
  have cut (i : Fin 17) (h : (X i : Poly 17) ∈ ({X 0,X 1,X 4} : Set _)) :
      (q ∘ X) i = 0 := by
    have l : cuts ≤ K := le_sup_right.trans (le_sup_left.trans le_sup_left)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (l (Ideal.subset_span h))
  have unit (x : ℂ) (hx : x ≠ 0) : IsUnit (q (C x)) :=
    ((isUnit_iff_ne_zero.mpr hx).map C).map q
  have two : IsUnit (2 : Poly 17 ⧸ K) := by simpa [map_ofNat] using unit 2 (by norm_num)
  have minus := unit _ c.minus
  simp only [map_sub,map_mul,map_pow,map_one,map_add] at minus
  have v := congrArg (fun x : ℂ => q (C x)) (mul_inv_cancel₀ (pow_ne_zero 2 c.nz))
  have w := congrArg (fun x : ℂ => q (C x))
    (mul_inv_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) c.minus))
  simp only [map_sub,map_mul,map_pow,map_one,map_ofNat] at v w
  have z : q (X 5) = q (C (a*ratio s u)*X 8) := Ideal.Quotient.eq.mpr (recover c loss)
  simp only [map_mul] at z
  have hn : Pivot.scale s u ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr c.spec.s1) (sub_ne_zero.mpr c.spec.u1)
  have result := solve_repaired (z := q ∘ X) two (unit _ c.nz) (unit _ c.data.hm) (unit _ hn) (unit _ c.data.hp)
    (unit _ c.spec.u0) z minus v w (cut 0 (by simp)) (cut 1 (by simp)) (cut 4 (by simp))
    (fun j => by
      rw [← profile_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show pivotIdeal s u a ⊔ vars 17^2 ≤ K from le_sup_left) (data.mem j)))
  apply Ideal.Quotient.eq.mp
  change q (X i) = q _
  rw [apply_tangent]
  exact congrFun result i

end
end Ericksen.AppendixJ.Plus
