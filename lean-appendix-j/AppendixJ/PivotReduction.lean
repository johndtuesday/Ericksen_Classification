import AppendixJ.PivotGraph

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 210000

theorem centered (s u a : ℂ) (i : Fin 17) : tangent s u a i ∈ vars 7 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have z (k : Fin 7) : Ideal.Quotient.mk (vars 7) (X k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
  fin_cases i <;> simp [tangent,linear,z]

theorem apply_tangent {B : Type*} [CommRing B] (q : Poly 17 →+* B) (s u a : ℂ)
    (i : Fin 17) :
    q (bind₁ (X ∘ collisionSlots.free) (tangent s u a i)) =
      linear (q (C a)) (q (C (gap s u))) (q (C (scale s u))) (q (C (ratio s u)))
        (q (C ((a^2)⁻¹))) (q (C ((2*(ratio s u*a^2-1))⁻¹)))
        ((q ∘ X) ∘ collisionSlots.free) i := by
  fin_cases i <;> simp [tangent,linear,map_ofNat]

variable {s u : ℝ} {a : ℂ}

theorem linear_terms (c : Chart s u a) (data : Trace s u a) (i : Fin 17) :
    X i - bind₁ (X ∘ collisionSlots.free) (tangent s u a i) ∈ pivotIdeal s u a ⊔ vars 17^2 := by
  let K := pivotIdeal s u a ⊔ vars 17^2
  let q := Ideal.Quotient.mk K
  have cut (i : Fin 17) (h : (X i : Poly 17) ∈ ({X 0,X 1,X 4} : Set _)) :
      (q ∘ X) i = 0 := by
    have l : cuts ≤ K := le_sup_right.trans le_sup_left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (l (Ideal.subset_span h))
  have unit (x : ℂ) (hx : x ≠ 0) : IsUnit (q (C x)) :=
    ((isUnit_iff_ne_zero.mpr hx).map C).map q
  have two : IsUnit (2 : Poly 17 ⧸ K) := by simpa [map_ofNat] using unit 2 (by norm_num)
  have plus := unit _ c.plus
  have minus := unit _ c.minus
  simp only [map_sub,map_mul,map_pow,map_one,map_add] at plus minus
  have v := congrArg (fun x : ℂ => q (C x)) (mul_inv_cancel₀ (pow_ne_zero 2 c.nz))
  have w := congrArg (fun x : ℂ => q (C x))
    (mul_inv_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) c.minus))
  simp only [map_sub,map_mul,map_pow,map_one,map_ofNat] at v w
  have result := solve two (unit _ c.nz) (unit _ c.m) (unit _ c.h) (unit _ c.p)
    (unit _ c.spec.u0) plus minus v w (cut 0 (by simp)) (cut 1 (by simp)) (cut 4 (by simp))
    (profile_zero data)
  apply Ideal.Quotient.eq.mp
  change q (X i) = q _
  rw [apply_tangent]
  exact congrFun result i

/-- The same solved linear graph applies to the 214 rows and to
every enlargement of their ideal, including the 700 rows. -/
theorem reduction (c : Chart s u a) (data : Trace s u a)
    {K : Ideal (Poly 17)} (inc : pivotIdeal s u a ≤ K) :
    ∃ G : Reduction K collisionSlots.free, G.tangent = tangent s u a :=
  reduction_of_linear _ (centered _ _ _) fun i => (sup_le_sup inc le_rfl) (linear_terms c data i)

end
end Ericksen.AppendixJ.Pivot
