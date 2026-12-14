import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Tactic

namespace Ericksen.AppendixJ
variable {ι K : Type*} [Field K]

/-- The weighted dilation of a coordinate state. -/
def scale (w : ι → ℕ) (u : Kˣ) (x : ι → K) (i : ι) := (u : K) ^ w i * x i

theorem scale_mul (w : ι → ℕ) (u v : Kˣ) (x : ι → K) :
    scale w u (scale w v x) = scale w (u*v) x := by
  funext i
  simp [scale, mul_pow, mul_assoc]

@[simp] theorem scale_one (w : ι → ℕ) (x : ι → K) : scale w 1 x = x := by
  funext i
  simp [scale]

/-- J.1.2, on any scale-invariant locus, including a single component.
One bracket of weight one trivializes the scale, also at singular states. -/
def bracketChart (w : ι → ℕ) (L : Set (ι → K))
    (stable : ∀ u x, x ∈ L → scale w u x ∈ L) (j : ι) (hj : w j = 1) :
    {x : ι → K // x ∈ L ∧ x j ≠ 0} ≃ Kˣ × {x : ι → K // x ∈ L ∧ x j = 1} where
  toFun x :=
    let u := Units.mk0 (x.val j) x.property.2
    (u, ⟨scale w u⁻¹ x.val, stable _ _ x.property.1, by simp [scale, hj, u, x.property.2]⟩)
  invFun p := ⟨scale w p.1 p.2.val, stable _ _ p.2.property.1,
    by simp [scale, hj, p.2.property.2]⟩
  left_inv x := by apply Subtype.ext; simp [scale_mul]
  right_inv p := by
    rcases p with ⟨u, x⟩
    have h : scale w u x.val j = (u : K) := by simp [scale, hj, x.property.2]
    have unitsEq : (Units.mk0 (scale w u x.val j) (by simp [h])) = u := Units.ext h
    apply Prod.ext
    · exact unitsEq
    · apply Subtype.ext
      simp [unitsEq, scale_mul]

/-- Transition from bracket j to k. On three overlapping charts the ratios compose. -/
theorem bracket_transition (x : ι → K) (j k l : ι) (hk : x k ≠ 0) :
    x l / x k * (x k / x j) = x l / x j := by
  field_simp

end Ericksen.AppendixJ
