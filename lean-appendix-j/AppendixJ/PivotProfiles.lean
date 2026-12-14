import AppendixJ.PivotSolve

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

/-- The first block in the linear terms of rows 0, 7, 18, 52 and 79. -/
def first {B : Type*} [CommRing B] (a m : B) (z : Fin 17 → B) :=
  a^2*z 3+a*z 6+a*z 10+m*(z 7+z 11)

def delta {B : Type*} [CommRing B] (a : B) (z : Fin 17 → B) :=
  z 10-3*a*z 11-z 15

/-- The fourth, fifth and sixth entries are scaled to clear the
denominators. Variables z₀, z₁ and z₄ are already set to zero. -/
def profile {B : Type*} [CommRing B] (a m h p u : B) (z : Fin 17 → B) : Fin 7 → B :=
  let F := first a m z
  let A := delta a z
  let D := h*z 16
  ![-4*F,
    2*a*(2*A-4*a*z 12+2*z 14-D)-8*F,
    4*(4*a*F+m*(A-z 14)),
    2*(p*a*(p*a^2+3)*z 8-(3*p*a^2+1)*z 5-p*a*h*z 13),
    -2*u*h*m*(p*a*h*z 13+p*a*(p*a^2-1)*z 8+(p*a^2-1)*z 5),
    2*(3*p*a*D-p*a*(3*p*a^2+7)*z 14+(11*p*a^2+1)*z 12-2*p*a*A),
    -2*(12*F+3*a*D+2*a*(2*p*a^2-3)*z 14+12*a^2*z 12-10*a*A)]

def selected : Fin 7 → Fin 214 := ![0,7,18,40,44,52,79]

def weights (p : ℂ) : Fin 7 → ℂ := ![1,1,1,p,p,p,1]

def cuts : Ideal (Poly 17) := Ideal.span {X 0,X 1,X 4}

def raw (s u : ℝ) (a : ℂ) (i : Fin 214) : Poly 17 :=
  translated a (Jet.firstList (Jet.ascending s u) i)

/-- These equalities only compare first-order Taylor coefficients.
They contain no invertibility or solution assumption. -/
def Trace (s u : ℝ) (a : ℂ) : Prop :=
  ∀ i, C (weights (ratio s u) i)*raw s u a (selected i) -
    profile (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C u) X i ∈
      cuts ⊔ vars 17^2

theorem raw_mem (s u : ℝ) (a : ℂ) (i : Fin 214) : raw s u a i ∈ shortSystem s u a :=
  (show Ideal.span (Set.range (translated a ∘ Jet.firstList (Jet.ascending s u))) ≤
    shortSystem s u a from le_sup_left) (Ideal.subset_span (Set.mem_range_self i))

theorem cuts_le (s u : ℝ) (a : ℂ) : cuts ≤ shortSystem s u a := le_sup_right

variable {s u : ℝ} {a : ℂ}

/-- The seven pivot equations alone, together with the three cuts. -/
def pivotIdeal (s u : ℝ) (a : ℂ) : Ideal (Poly 17) :=
  Ideal.span (Set.range (raw s u a ∘ selected)) ⊔ cuts

theorem selected_mem (s u : ℝ) (a : ℂ) (i : Fin 7) :
    raw s u a (selected i) ∈ pivotIdeal s u a :=
  (show Ideal.span (Set.range (raw s u a ∘ selected)) ≤ pivotIdeal s u a from
    le_sup_left) (Ideal.subset_span (Set.mem_range_self i))

theorem pivot_le (s u : ℝ) (a : ℂ) : pivotIdeal s u a ≤ shortSystem s u a := by
  refine sup_le (Ideal.span_le.mpr ?_) (cuts_le s u a)
  rintro _ ⟨i,rfl⟩
  exact raw_mem _ _ _ _

theorem Trace.mem (data : Trace s u a) (i : Fin 7) :
    profile (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C u) X i ∈
      pivotIdeal s u a ⊔ vars 17^2 := by
  let K := pivotIdeal s u a ⊔ vars 17^2
  have l : pivotIdeal s u a ≤ K := le_sup_left
  have h : cuts ⊔ vars 17^2 ≤ K := sup_le_sup le_sup_right le_rfl
  simpa only [sub_sub_cancel] using K.sub_mem
    (K.mul_mem_left (C (weights (ratio s u) i)) (l (selected_mem s u a i))) (h (data i))

theorem profile_map {B : Type*} [CommRing B] (q : Poly 17 →+* B) (a m h p u : ℂ)
    (i : Fin 7) :
    q (profile (C a) (C m) (C h) (C p) (C u) X i) =
      profile (q (C a)) (q (C m)) (q (C h)) (q (C p)) (q (C u)) (q ∘ X) i := by
  fin_cases i <;> simp [profile,first,delta,map_ofNat]

theorem profile_zero (data : Trace s u a) :
    let q := Ideal.Quotient.mk (pivotIdeal s u a ⊔ vars 17^2)
    ∀ i, profile (q (C a)) (q (C (gap s u))) (q (C (scale s u))) (q (C (ratio s u)))
      (q (C u)) (q ∘ X) i = 0 := by
  intro q i
  rw [← profile_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (data.mem i)

end
end Ericksen.AppendixJ.Pivot
