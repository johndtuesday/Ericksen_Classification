import AppendixJ.SectionTaylor

namespace Ericksen.AppendixJ.Section
open MvPolynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 1700000

/-- Variables in this ideal are displacements. The cuts are imposed
only after translating the already differentiated ambient equations. -/
def translated (a : ℂ) (p : Poly 17) : Poly 17 :=
  bind₁ (fun i => X i + C (cylinderPoint a i)) p

def fixedIdeal {n : ℕ} (a : ℂ) (rows : Fin n → Poly 17) : Ideal (Poly 17) :=
  Ideal.span (Set.range (translated a ∘ rows)) ⊔ Ideal.span {X 0,X 1,X 4}

variable {n : ℕ} {a : ℂ} {rows : Fin n → Poly 17}
    {B : Type*} [CommRing B] [Algebra ℂ B] (x : Fin 17 → B)

def displacement (a : ℂ) (x : Fin 17 → B) (i : Fin 17) :=
  x i - algebraMap ℂ B (cylinderPoint a i)

theorem translated_eval (a : ℂ) (p : Poly 17) :
    aeval (displacement a x) (translated a p) = aeval x p := by
  rw [translated,aeval_bind₁]
  simp only [map_add,aeval_X,aeval_C,displacement,sub_add_cancel]

theorem fixed_vanish (zero : ∀ i, aeval x (rows i) = 0) :
    let z := displacement a x
    let q := Ideal.Quotient.mk (collisionIdeal z)
    fixedIdeal a rows ≤ RingHom.ker (aeval (q ∘ z)) := by
  let z := displacement a x
  let q := Ideal.Quotient.mk (collisionIdeal z)
  have comm (p : Poly 17) : aeval (q ∘ z) p = q (aeval z p) := by
    have e : aeval (R := ℂ) (q ∘ z) =
        (Ideal.Quotient.mkₐ ℂ (collisionIdeal z)).comp (aeval z) := by
      apply algHom_ext
      intro j
      rw [aeval_X,AlgHom.comp_apply,aeval_X]
      rfl
    rw [e]
    rfl
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval (q ∘ z) (translated a (rows i)) = 0
    rw [comm,translated_eval,zero,map_zero]
  · have cut (i : Fin 17) (h : z i ∈ ({z 0,z 1,z 4} : Set B)) :
        (X i : Poly 17) ∈ RingHom.ker (aeval (q ∘ z)) := by
      rw [RingHom.mem_ker,aeval_X]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)
    apply Ideal.span_le.mpr
    rintro _ (rfl | rfl | rfl)
    · exact cut 0 (by simp)
    · exact cut 1 (by simp)
    · exact cut 4 (by simp)

theorem centered_image [IsLocalRing B]
    (center : maximalIdeal B = Ideal.span (Set.range (displacement a x))) :
    let z := displacement a x
    let q := Ideal.Quotient.mk (collisionIdeal z)
    Ideal.span (Set.range (q ∘ z)) ≤ (maximalIdeal B).map q := by
  intro z q
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [center]
  exact Ideal.mem_map_of_mem q (Ideal.subset_span (Set.mem_range_self i))

theorem cubic_cut [IsLocalRing B] {U : FixedAngleInput}
    (center : maximalIdeal B = Ideal.span (Set.range (displacement a x)))
    (zero : ∀ i, aeval x (rows i) = 0) (data : CubicData (fixedIdeal a rows) U a) :
    IndependentCut U a (displacement a x) :=
  data.specialize (centered_image x center) (fixed_vanish x zero)

theorem quartic_cut [IsLocalRing B]
    (center : maximalIdeal B = Ideal.span (Set.range (displacement a x)))
    (zero : ∀ i, aeval x (rows i) = 0) (data : QuarticData (fixedIdeal a rows) a) :
    FixedCollisionData a (displacement a x) :=
  data.specialize (centered_image x center) (fixed_vanish x zero)

end
end Ericksen.AppendixJ.Section
