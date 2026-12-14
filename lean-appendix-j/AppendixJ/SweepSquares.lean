import AppendixJ.SweepLayout
import AppendixJ.TiltPowers

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Pivot
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u a : ℂ} {q : Fin 214 → Poly 7}

/-- On this cut the coefficient at the other end of the pencil is
irrelevant. In particular the proof does not divide by D or by a
discriminant. -/
theorem tail_unit (c : Chart s u a) : tailCoeff s u a ≠ 0 :=
  div_ne_zero (mul_ne_zero c.minus (sub_ne_zero.mpr c.spec.su))
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr c.spec.s1) c.spec.u0)
      (pow_ne_zero _ c.nz))

theorem sixth (c : Chart s u a) (t : Table s u a q) (I : Ideal (Poly 7))
    (rows : listQ q ⊆ I) (inc : stageThree a ≤ I) (cut2 : X 0 ∈ I)
    (z9 : X 3 ∈ I) : X 6^2 ∈ I := by
  have h : row55 s u a ∈ I := by
    simpa only [sub_sub_cancel] using
      I.sub_mem (show q 55 ∈ I from rows (Or.inl (by simp))) (inc t.at55)
  apply cancel I (tail_unit c)
  apply cancel I (lead_ne c)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [row55,pencil,Ideal.Quotient.eq_zero_iff_mem.mpr cut2,
    Ideal.Quotient.eq_zero_iff_mem.mpr z9] using Ideal.Quotient.eq_zero_iff_mem.mpr h

def before (a : ℂ) : Fin 6 → Poly 7 := ![X 5,X 1,L a,T a,X 3,X 6]

theorem readings (a : ℂ) (j : Fin 6) :
    (layout a).readings j = bind₁ restrictToSix (before a j) := by
  fin_cases j <;> simp [before,L,T,layout,order,ordinaryReadings,restrictToSix]

/-- A six-square witness on the ordinary section at every angle of
the rank-seven chart. The input rows are the nine ambient quadratics. -/
theorem six (c : Chart s u a) (t : Table s u a q) :
    PowerWitness ((bind₁ restrictToSix) '' listQ q) (layout a).readings (layout a).powers := by
  intro j
  let H := Ideal.span ((bind₁ restrictToSix) '' listQ q ∪ (layout a).readings '' {i | i < j})
  let I := Ideal.comap (bind₁ restrictToSix) H
  have rows : listQ q ⊆ I := fun f hf =>
    show bind₁ restrictToSix f ∈ H from Ideal.subset_span (Or.inl ⟨f,hf,rfl⟩)
  have cut2 : X 0 ∈ I := by
    change bind₁ restrictToSix (X 0) ∈ H
    rw [bind₁_X_right]
    exact H.zero_mem
  have old (i : Fin 6) (lt : i < j) : before a i ∈ I :=
    show bind₁ restrictToSix (before a i) ∈ H from
      Ideal.subset_span (Or.inr ⟨i,lt,readings a i⟩)
  have sq := squares c t I rows
  rw [readings,← map_pow]
  change before a j ^ 2 ∈ I
  fin_cases j
  · exact sq.1
  · exact (sq.2 (old 0 (by decide))).1
  · exact (sq.2 (old 0 (by decide))).2.2 (old 1 (by decide))
  · exact last_square (old 2 (by decide)) (sq.2 (old 0 (by decide))).2.1
  · exact ninth c t _ rows (stageThree_le (old 0 (by decide)) (old 1 (by decide))
      (old 2 (by decide)) (old 3 (by decide)))
  · exact sixth c t _ rows (stageThree_le (old 0 (by decide)) (old 1 (by decide))
      (old 2 (by decide)) (old 3 (by decide))) cut2 (old 4 (by decide))

end
end Ericksen.AppendixJ.Sweep
