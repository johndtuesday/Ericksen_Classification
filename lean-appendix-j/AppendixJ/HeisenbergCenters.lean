import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- Simultaneous nullity for the two diagonal vector metrics, with the
middle stretch rescaled to one and the labels in the tangent replay order. -/
def jointNullCenter (s u : ℂ) (b : Fin 3 → ℂ) : Prop :=
  b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0 ∧ s * b 0 ^ 2 + b 1 ^ 2 + u * b 2 ^ 2 = 0

/-- No projective solution is lost by setting the first coordinate to one. -/
theorem center_first_ne_zero {s u : ℂ} (hu : u ≠ 1) {b : Fin 3 → ℂ}
    (null : jointNullCenter s u b) (nz : b ≠ 0) : b 0 ≠ 0 := by
  intro zero
  obtain ⟨a,d⟩ := null
  rw [zero,zero_pow (by decide : 2 ≠ 0),zero_add] at a
  have h : (u-1) * b 2 ^ 2 = 0 := by linear_combination d - a - s * (congrArg (· ^ 2) zero)
  have z : b 2 = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
    ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hu))
  have y : b 1 = 0 := by simpa [z] using a
  exact nz (by funext i; fin_cases i <;> assumption)

/-- In the chart b₀=1 the two null equations determine both remaining
squares. The spectral identity is s−1 = h(u−1). -/
theorem normalized_center_iff {s u h : ℂ} (hu : u ≠ 1) (ratio : s-1 = h*(u-1)) (v w : ℂ) :
    jointNullCenter s u ![1,v,w] ↔ v^2 = h-1 ∧ w^2 = -h := by
  change (1^2 + v^2 + w^2 = 0 ∧ s * 1^2 + v^2 + u*w^2 = 0) ↔ _
  constructor
  · rintro ⟨g,d⟩
    have eq : (u-1)*(w^2+h) = 0 := by linear_combination d-g-ratio
    have last := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hu)
    exact ⟨by linear_combination g-last, by linear_combination last⟩
  · rintro ⟨v2,w2⟩
    rw [v2,w2]
    constructor
    · ring
    · linear_combination ratio

/-- Normalizing a nonvertex center retains both metric equations. -/
theorem divide_center {s u : ℂ} {b : Fin 3 → ℂ} (null : jointNullCenter s u b)
    (nz : b 0 ≠ 0) : jointNullCenter s u ![1,b 1 / b 0,b 2 / b 0] := by
  obtain ⟨a,d⟩ := null
  constructor
  · change 1^2 + (b 1/b 0)^2 + (b 2/b 0)^2 = 0
    field_simp [nz]; linear_combination a
  · change s*1^2 + (b 1/b 0)^2 + u*(b 2/b 0)^2 = 0
    field_simp [nz]; linear_combination d

/-- The two choices of a nonzero complex square root. -/
def signValue (z : ℂ) (e : Bool) : ℂ := if e then -z else z

theorem signValue_injective {z : ℂ} (nz : z ≠ 0) : Function.Injective (signValue z) := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact False.elim (nz (by change z = -z at eq; linear_combination eq / 2))
  · exact False.elim (nz (by change -z = z at eq; linear_combination -eq / 2))
  · rfl

/-- Exactly four normalized centers, including both independent sign changes. -/
noncomputable def centerSigns {s u h : ℂ} (hu : u ≠ 1) (ratio : s-1 = h*(u-1))
    (h0 : h ≠ 0) (h1 : h ≠ 1) :
    Bool × Bool ≃ {c : ℂ × ℂ // jointNullCenter s u ![1,c.1,c.2]} := by
  classical
  let ev := IsAlgClosed.exists_pow_nat_eq (h-1) (by decide : 0 < 2)
  let ew := IsAlgClosed.exists_pow_nat_eq (-h) (by decide : 0 < 2)
  let v := Classical.choose ev
  let w := Classical.choose ew
  have hv : v^2 = h-1 := Classical.choose_spec ev
  have hw : w^2 = -h := Classical.choose_spec ew
  have vn : v ≠ 0 := fun zz => sub_ne_zero.mpr h1 (by simpa [zz] using hv.symm)
  have wn : w ≠ 0 := fun zz => h0 (by simpa [zz] using hw.symm)
  let f (e : Bool × Bool) : {c : ℂ × ℂ // jointNullCenter s u ![1,c.1,c.2]} :=
    ⟨(signValue v e.1, signValue w e.2), (normalized_center_iff hu ratio _ _).mpr
      (by cases e with | mk i j => cases i <;> cases j <;> simp [signValue,hv,hw])⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    exact Prod.ext (signValue_injective vn (congrArg (fun t => t.val.1) eq))
      (signValue_injective wn (congrArg (fun t => t.val.2) eq))
  · rintro ⟨⟨x,y⟩,xy⟩
    obtain ⟨hx,hy⟩ := (normalized_center_iff hu ratio x y).mp xy
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hx.trans hv.symm) with rfl | rfl <;>
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.trans hw.symm) with rfl | rfl
    · exact ⟨(false,false),rfl⟩
    · exact ⟨(false,true),rfl⟩
    · exact ⟨(true,false),rfl⟩
    · exact ⟨(true,true),rfl⟩

/-- The nine bracket entries [b₂ b, -b₁ b, b₀ b] and the eight zero
derivative entries, in the exact seventeen-column order of the replay. -/
def heisenbergState (v w : ℂ) : Fin 17 → ℂ :=
  ![w,w*v,w*w,-v,-v*v,-v*w,1,v,w,0,0,0,0,0,0,0,0]

/-- Slot 6 fixes the bracket scale. Slots 7 and 8 recover the sign choices,
so no two distinct normalized centers give the same projective bracket. -/
theorem heisenberg_scale_unique (v w v' w' t : ℂ)
    (same : ∀ i, t * heisenbergState v w i = heisenbergState v' w' i) :
    t = 1 ∧ v = v' ∧ w = w' := by
  have scale : t = 1 := by simpa [heisenbergState] using same 6
  exact ⟨scale, by simpa [scale,heisenbergState] using same 7,
    by simpa [scale,heisenbergState] using same 8⟩

end Ericksen.AppendixJ
