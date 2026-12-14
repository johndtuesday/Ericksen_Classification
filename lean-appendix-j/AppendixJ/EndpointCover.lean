import AppendixJ.SectionComponent
import AppendixJ.ExceptionalCharts

namespace Ericksen.AppendixJ
open MvPolynomial

/-- The output needed from the pairwise resultant computation is only a
necessary condition on a common failure of the three witnesses. No common
root in the other spectral variable is inferred from this condition. -/
def EndpointElimination (s u : ℝ) (d : Fin 3 → ℝ) : Prop :=
  let h := (s-1)/(u-1)
  (∀ i, d i = 0) → h*(h-1)*(h-2) = 0

theorem endpoint_failure_gap {s u : ℝ} (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    {d : Fin 3 → ℝ} (elim : EndpointElimination s u d) (fail : ∀ i, d i = 0) :
    s = 2*u-1 := by
  have den := sub_ne_zero.mpr u1
  have nz := div_ne_zero (sub_ne_zero.mpr s1) den
  have one : (s-1)/(u-1)-1 ≠ 0 := by
    intro h
    have eq := (div_eq_iff den).mp (sub_eq_zero.mp h)
    exact su (by linarith)
  have h2 := (mul_eq_zero.mp (elim fail)).resolve_left (mul_ne_zero nz one)
  have eq := (div_eq_iff den).mp (sub_eq_zero.mp h2)
  linarith

theorem endpoint_cover {s u : ℝ} (pos : 0 < s) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    {d : Fin 3 → ℝ} (elim : EndpointElimination s u d) :
    d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 ∨
      (s = 2*u-1 ∧ 1/2 < u ∧ 17447*u-4688 ≠ 0) := by
  by_cases a : d 0 = 0
  · by_cases b : d 1 = 0
    · by_cases c : d 2 = 0
      · have gap := endpoint_failure_gap s1 u1 su elim (by
          intro i; fin_cases i <;> assumption)
        exact Or.inr (Or.inr (Or.inr ⟨gap,by linarith,(endpoint_pivot_positive pos gap).ne'⟩))
      · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

/-- Each alternative supplies rows in its own quotient. One must select a
chart before passing to the section ring. No simultaneous choice of cuts
or common system of pivots in those four rings is required. -/
theorem endpoint_section_available {A : Type*} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (x : Fin 17 → A) {s u : ℝ} (pos : 0 < s) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    {d : Fin 3 → ℝ} (elim : EndpointElimination s u d)
    (first : d 0 ≠ 0 → RowsAtSection endpointFirst x)
    (second : d 1 ≠ 0 → RowsAtSection endpointSecond x)
    (third : d 2 ≠ 0 → RowsAtSection endpointThird x)
    (gap : s = 2*u-1 → 17447*u-4688 ≠ 0 → RowsAtSection endpointGap x) :
    ∃ c : NormalSection 5 8, RowsAtSection c x := by
  rcases endpoint_cover pos s1 u1 su elim with h | h | h | ⟨eq,_,nz⟩
  · exact ⟨_,first h⟩
  · exact ⟨_,second h⟩
  · exact ⟨_,third h⟩
  · exact ⟨_,gap eq nz⟩

/-- At zero mixing this gives the bound on a prime component missing
one point of the line, conditional on the recorded denominator and row data. -/
theorem endpoint_component_bound (I : Ideal (MvPolynomial (Fin 17) ℂ)) [I.IsPrime]
    (hit : cylinderPoint 0 ∈ zeroLocus I) (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I)
    {s u : ℝ} (pos : 0 < s) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    {d : Fin 3 → ℝ} (elim : EndpointElimination s u d)
    (first : d 0 ≠ 0 → RowsAtSection endpointFirst (sectionCoordinates I 0 hit))
    (second : d 1 ≠ 0 → RowsAtSection endpointSecond (sectionCoordinates I 0 hit))
    (third : d 2 ≠ 0 → RowsAtSection endpointThird (sectionCoordinates I 0 hit))
    (gap : s = 2*u-1 → 17447*u-4688 ≠ 0 → RowsAtSection endpointGap (sectionCoordinates I 0 hit)) :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ I) ≤ 3 := by
  obtain ⟨c,rows⟩ := endpoint_section_available _ pos s1 u1 su elim first second third gap
  exact section_component_bound I 0 hit c outside rows

end Ericksen.AppendixJ
