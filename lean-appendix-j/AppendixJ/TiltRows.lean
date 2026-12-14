import AppendixJ.TiltBlock

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 190000

def W : Poly 7 := X 2+X 4
def L (a : ℂ) : Poly 7 := X 4+C (1/(2*a))*X 6
def T (a : ℂ) : Poly 7 := X 2-C (1/(2*a))*X 6

def five : Fin 5 → Fin 214 := ![28,41,76,109,110]
def multiples (a : ℂ) : Fin 5 → ℂ := ![4*a,4,4,4,4*a]

/-- These are the columns of the five quadratic rows in the quotient
by z₁₃. Keeping W as a sum avoids introducing a new coordinate. -/
def middle (a m : ℂ) : Fin 5 → Poly 7 :=
  block (C (m/a^2)) ((X 1)^2) (C (m/a)*X 1*W) (C m*W^2)
    (C m*(W*X 4)) (C (m/a)*(W*X 6))

def stageTwo : Ideal (Poly 7) := Ideal.span {X 5,X 1,W^2,W*X 4,W*X 6}
def stageThree (a : ℂ) : Ideal (Poly 7) := Ideal.span {X 5,X 1,L a,T a}

theorem cancel (I : Ideal (Poly 7)) {c : ℂ} {p : Poly 7} (cn : c ≠ 0)
    (e : C c*p ∈ I) : p ∈ I :=
  (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr cn).map C)).mp e

theorem remove {I J : Ideal (Poly 7)} {f p : Poly 7} {c : ℂ} (le : J ≤ I) (mem : f ∈ I)
    (eq : f-C c*p ∈ J) (cn : c ≠ 0) : p ∈ I := by
  apply cancel I cn
  simpa only [sub_sub_cancel] using I.sub_mem mem (le eq)

theorem multiples_ne {a : ℂ} (an : a ≠ 0) (i : Fin 5) : multiples a i ≠ 0 := by
  fin_cases i <;> simp [multiples,an]

/-- Restriction to the first hyperplane, with no divisions by
additional normal pivots. The qᵢ are homogeneous corrected rows. -/
def MiddleData (s u a : ℂ) (q : Fin 214 → Poly 7) : Prop :=
  ∀ i, q (five i) - C (multiples a i)*middle a (gap s u) i ∈ Ideal.span {X 5}

variable {s u a : ℂ} {q : Fin 214 → Poly 7} {I : Ideal (Poly 7)}

theorem middle_mem (c : Chart s u a) (data : MiddleData s u a q)
    (rows : ∀ i, q (five i) ∈ I) (f : X 5 ∈ I) (i : Fin 5) :
    middle a (gap s u) i ∈ I :=
  remove ((Ideal.span_singleton_le_iff_mem _).mpr f) (rows i) (data i) (multiples_ne c.nz i)

theorem middle_columns (c : Chart s u a) (h : ∀ i, middle a (gap s u) i ∈ I) :
    (X 1)^2 ∈ I ∧ W^2 ∈ I ∧ W*X 4 ∈ I ∧ W*X 6 ∈ I := by
  let j := Ideal.Quotient.mk I
  have zero (i : Fin 5) := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  simp only [middle,block_map] at zero
  obtain ⟨y,_,d,e,t⟩ := block_zero zero
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp y,
    cancel I c.m (Ideal.Quotient.eq_zero_iff_mem.mp d),
    cancel I c.m (Ideal.Quotient.eq_zero_iff_mem.mp e),
    cancel I (div_ne_zero c.m c.nz) (Ideal.Quotient.eq_zero_iff_mem.mp t)⟩

theorem stageTwo_le (f : X 5 ∈ I) (y : X 1 ∈ I)
    (h : W^2 ∈ I ∧ W*X 4 ∈ I ∧ W*X 6 ∈ I) : stageTwo ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl|rfl|rfl)
  exacts [f,y,h.1,h.2.1,h.2.2]

theorem stageThree_le (f : X 5 ∈ I) (y : X 1 ∈ I) (l : L a ∈ I) (t : T a ∈ I) :
    stageThree a ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl|rfl)
  exacts [f,y,l,t]

theorem last_square (l : L a ∈ I) (w : W^2 ∈ I) : T a ^2 ∈ I := by
  have eq : T a ^ 2 = W^2 - (W+T a)*L a := by unfold T W L; ring
  rw [eq]
  exact I.sub_mem w (I.mul_mem_left _ l)

end
end Ericksen.AppendixJ.Pivot
