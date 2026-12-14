import AppendixJ.TiltPencil

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

def firstFactor (s u a : ℂ) :=
  8*a*u*(s-1)^2 / ((u-1)*(Angle.gm s u).eval (a^2))

def nextFactor (s u a : ℂ) :=
  32*(Angle.gm s u).eval (a^2) / ((u-1)*s)

/-- The last pair is restricted only after the earlier equations
have been taken on the full seven-variable space. -/
structure Table (s u a : ℂ) (q : Fin 214 → Poly 7) : Prop where
  at156 : q 156 = C (firstFactor s u a)*X 5^2
  middle : MiddleData s u a q
  at51 : q 51 - C (nextFactor s u a)*L a^2 ∈ stageTwo
  at55 : q 55 - row55 s u a ∈ stageThree a
  at178 : q 178 - row178 s u a ∈ stageThree a

def listQ (q : Fin 214 → Poly 7) : Set (Poly 7) :=
  {q 156,q 51,q 55,q 178} ∪ Set.range (q ∘ five)

variable {s u a : ℂ} {q : Fin 214 → Poly 7}
variable (c : Chart s u a) (t : Table s u a q)
include c

theorem factors_ne : firstFactor s u a ≠ 0 ∧ nextFactor s u a ≠ 0 := by
  have gm : (Angle.gm s u).eval (a^2) ≠ 0 := by
    rw [(factors c).2]
    exact mul_ne_zero (sub_ne_zero.mpr c.spec.su) c.minus
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  exact ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) c.nz) c.spec.u0)
    (pow_ne_zero _ sn)) (mul_ne_zero un gm),div_ne_zero (mul_ne_zero (by norm_num) gm)
      (mul_ne_zero un c.spec.s0)⟩

include t
theorem squares (I : Ideal (Poly 7)) (rows : listQ q ⊆ I) :
    X 5^2 ∈ I ∧ (X 5 ∈ I →
      X 1^2 ∈ I ∧ W^2 ∈ I ∧ (X 1 ∈ I → L a^2 ∈ I)) := by
  have h : q 156 ∈ I := rows (Or.inl (Set.mem_insert _ _))
  rw [t.at156] at h
  refine ⟨cancel I (factors_ne c).1 h,fun f => ?_⟩
  obtain ⟨y,d,e,b⟩ := middle_columns c (middle_mem c t.middle
    (fun i => rows (Or.inr (Set.mem_range_self i))) f)
  exact ⟨y,d,fun z => remove (stageTwo_le f z ⟨d,e,b⟩)
    (rows (Or.inl (by simp))) t.at51 (factors_ne c).2⟩

theorem ninth (I : Ideal (Poly 7)) (rows : listQ q ⊆ I) (inc : stageThree a ≤ I) :
    X 3^2 ∈ I := by
  have first : row55 s u a ∈ I := by
    simpa only [sub_sub_cancel] using
      I.sub_mem (show q 55 ∈ I from rows (Or.inl (by simp))) (inc t.at55)
  have last : row178 s u a ∈ I := by
    simpa only [sub_sub_cancel] using
      I.sub_mem (show q 178 ∈ I from rows (Or.inl (by simp))) (inc t.at178)
  apply cancel I (mul_ne_zero (show (48 : ℂ) ≠ 0 by norm_num) (lead_ne c))
  rw [← pencil_difference c]
  exact I.sub_mem (I.mul_mem_left _ last) (I.mul_mem_left _ first)

omit c t in
theorem order_eq (a : ℂ) :
    independentReadings a ∘ Equiv.swap 1 4 =
      (![X 5,X 1,L a,T a,X 3] : Fin 5 → Poly 7) := by
  funext i
  fin_cases i <;> rfl

/-- Move z₉ to the end. The other equations now isolate its square
using just the two rows of the pencil. -/
theorem powers : PowerWitness (listQ q) (independentReadings a ∘ Equiv.swap 1 4)
    (fun _ => 2) := by
  rw [order_eq]
  intro j
  let d : Fin 5 → Poly 7 := ![X 5,X 1,L a,T a,X 3]
  let I := Ideal.span (listQ q ∪ d '' {i | i < j})
  have rows : listQ q ⊆ I := fun _ h => Ideal.subset_span (Or.inl h)
  have old (i : Fin 5) (lt : i < j) : d i ∈ I :=
    Ideal.subset_span (Or.inr ⟨i,lt,rfl⟩)
  have sq := squares c t I rows
  change d j ^ 2 ∈ I
  fin_cases j
  · exact sq.1
  · exact (sq.2 (old 0 (by decide))).1
  · exact (sq.2 (old 0 (by decide))).2.2 (old 1 (by decide))
  · exact last_square (old 2 (by decide)) (sq.2 (old 0 (by decide))).2.1
  · exact ninth c t _ rows (stageThree_le (old 0 (by decide)) (old 1 (by decide))
      (old 2 (by decide)) (old 3 (by decide)))

end
end Ericksen.AppendixJ.Pivot
