import AppendixJ.ChartSpectrum

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- In descending order the normalized triple is (s,1,u).
The second argument of each predicate is the axial stretch ratio. -/
def sixOrders (T : ℝ → ℝ → Prop) (s u : ℝ) :=
  T s u ∧ T (1/s) (u/s) ∧ T u s ∧ T (1/u) (s/u) ∧ T (u/s) (1/s) ∧ T (s/u) (1/u)

variable {s u : ℝ}

theorem orders {A : Type} [CommRing A] [Algebra ℂ A] {F G : LabelFrame A}
    (d : F.d = ![(s:ℂ),1,(u:ℂ)]) (rel : F.charts G)
    {x y : ℝ} (l : G.d 0/G.d 1 = x) (r : G.d 2/G.d 1 = y)
    {T : ℝ → ℝ → Prop} (check : sixOrders T s u) : T x y := by
  have use_pair {p q : ℝ} (h : T p q) (e : (p:ℂ) = x) (f : (q:ℂ) = y) : T x y :=
    Complex.ofReal_injective e ▸ Complex.ofReal_injective f ▸ h
  obtain ⟨a,b,c,e,f,g⟩ := check
  rcases rel with rfl|rfl|rfl|rfl|rfl|rfl
  · apply use_pair a <;> simp [← l,← r,d]
  · change F.d 1/F.d 0 = _ at l
    change F.d 2/F.d 0 = _ at r
    apply use_pair b <;> simp [← l,← r,d]
  · change F.d 2/F.d 1 = _ at l
    change F.d 0/F.d 1 = _ at r
    apply use_pair c <;> simp [← l,← r,d]
  · change F.d 1/F.d 2 = _ at l
    change F.d 0/F.d 2 = _ at r
    apply use_pair e <;> simp [← l,← r,d]
  · change F.d 2/F.d 0 = _ at l
    change F.d 1/F.d 0 = _ at r
    apply use_pair f <;> simp [← l,← r,d]
  · change F.d 0/F.d 2 = _ at l
    change F.d 1/F.d 2 = _ at r
    apply use_pair g <;> simp [← l,← r,d]

/-- The extreme member of a positive, strictly ordered triple cannot
be its geometric mean. -/
theorem extreme (hs : 1 < s) (hu : 0 < u) (lo : u < 1) :
    s ≠ u^2 ∧ 1/s ≠ (u/s)^2 ∧ u ≠ s^2 ∧ 1/u ≠ (s/u)^2 := by
  have p := zero_lt_one.trans hs
  have a : u^2 < s := (show u^2 < 1 by nlinarith).trans hs
  have b : u < s^2 := lo.trans (by nlinarith : (1:ℝ) < s^2)
  refine ⟨a.ne',fun h => a.ne' ?_,b.ne,fun h => b.ne ?_⟩
  · field_simp at h
    exact mul_right_cancel₀ p.ne' (by simpa only [pow_two] using h)
  · field_simp at h
    exact mul_right_cancel₀ hu.ne' (by simpa only [pow_two] using h)

theorem middle (hs : 0 < s) : u/s = (1/s)^2 ↔ u*s = 1 := by
  rw [div_pow,one_pow,div_eq_div_iff hs.ne' (pow_ne_zero _ hs.ne'),one_mul,pow_two,← mul_assoc]
  simpa using (mul_left_inj' hs.ne' : u*s*s = 1*s ↔ u*s = 1)

end
end Ericksen.AppendixJ.Sweep
