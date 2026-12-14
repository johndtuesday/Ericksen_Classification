import AppendixJ.SectionRows
import AppendixJ.PointCoordinates
import AppendixJ.ClosedPointDimension

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

variable {s n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Track the angle at its current value, including the displacement x₉ + x₀. -/
noncomputable def movingNormals (x : Fin 17 → A) (i : Fin 17) : A :=
  x i - Polynomial.aeval (x 0) (cylinderPolynomials i)

/-- Normalize scale and impose exactly the two measurements of the chart. -/
noncomputable def sectionIdeal (c : NormalSection s n) (x : Fin 17 → A) : Ideal A :=
  Ideal.span {movingNormals x 1, measurement c.slots.first (movingNormals x),
    measurement c.slots.second (movingNormals x)}

omit [Algebra ℂ A] in
theorem measurement_map {B : Type*} [CommRing B] (f : A →+* B) (cut : NormalCut)
    (z : Fin 17 → A) : measurement cut (f ∘ z) = f (measurement cut z) := by
  simp [measurement]

variable [IsLocalRing A]

/-- Each moving normal belongs to the maximal ideal even though the point
coordinates are centered at the fixed angle a. -/
theorem moving_normals_centered (x : Fin 17 → A) (a : ℂ)
    (point : maximalIdeal A = Ideal.span (Set.range fun i => x i - algebraMap ℂ A (cylinderPoint a i))) :
    ∀ i, movingNormals x i ∈ maximalIdeal A := by
  have mem (i : Fin 17) : x i - algebraMap ℂ A (cylinderPoint a i) ∈ maximalIdeal A := by
    rw [point]
    exact Ideal.subset_span (Set.mem_range_self i)
  have angle : x 0 - algebraMap ℂ A a ∈ maximalIdeal A := by
    simpa [cylinderPoint,cylinderPolynomials] using mem 0
  intro i
  by_cases h : i = 9
  · subst i
    simpa [movingNormals,cylinderPoint,cylinderPolynomials,sub_eq_add_neg,add_assoc,add_comm,
      add_left_comm] using (maximalIdeal A).add_mem (mem 9) angle
  · by_cases k : i = 0
    · simp [movingNormals,cylinderPolynomials,k]
    · by_cases l : i = 1 <;> simpa [movingNormals,cylinderPolynomials,k,h,l,cylinderPoint] using mem i

theorem section_through_center (c : NormalSection s n) (x : Fin 17 → A)
    (centered : ∀ i, movingNormals x i ∈ maximalIdeal A) :
    sectionIdeal c x ≤ maximalIdeal A := by
  have cut (d : NormalCut) : measurement d (movingNormals x) ∈ maximalIdeal A :=
    (maximalIdeal A).sub_mem (centered d.left) ((maximalIdeal A).mul_mem_left _ (centered d.right))
  apply Ideal.span_le.mpr
  rintro _ (rfl | rfl | rfl)
  · exact centered 1
  · exact cut _
  · exact cut _

/-- Row data on the actual quotient, expressed using the image of the
ambient maximal ideal so no local instance on the quotient is presumed. -/
def RowsAtSection (c : NormalSection s n) (x : Fin 17 → A) : Prop :=
  let q := Ideal.Quotient.mk (sectionIdeal c x)
  SectionRows c (q ∘ movingNormals x) ((maximalIdeal A).map q)

variable [IsNoetherianRing A]

/-- Descend to the three-cut local ring, recover all transverse coordinates
there, and lift nilpotence back to radical membership upstairs. -/
theorem section_normals_in_radical (c : NormalSection s n) (x : Fin 17 → A)
    (through : sectionIdeal c x ≤ maximalIdeal A) (rows : RowsAtSection c x) :
    ∀ i, movingNormals x i ∈ (sectionIdeal c x).radical := by
  let K := sectionIdeal c x
  let B := A ⧸ K
  let q := Ideal.Quotient.mk K
  let z := q ∘ movingNormals x
  haveI : Nontrivial B := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top through)
  letI := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have contract : (maximalIdeal B).comap q = maximalIdeal A :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
  have image : (maximalIdeal A).map q = maximalIdeal B := by
    rw [← contract, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have track : z 0 = 0 := by simp [z,movingNormals,cylinderPolynomials]
  have scale : z 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have first : measurement c.slots.first z = 0 := by
    rw [show z = q ∘ movingNormals x from rfl, measurement_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have second : measurement c.slots.second z = 0 := by
    rw [show z = q ∘ movingNormals x from rfl, measurement_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  change SectionRows c z ((maximalIdeal A).map q) at rows
  rw [image] at rows
  obtain ⟨e,he⟩ := section_transverse_nilpotent c z track scale first second rows
  intro i
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_pow]
  have mem := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := z) i)) e
  rw [he] at mem
  exact mem

/-- The line need only miss this component at one parameter. Its separating
polynomial then controls longitudinal contact, without fixing the mixing
angle as a fourth equation. -/
theorem section_local_dimension (c : NormalSection s n) (x : Fin 17 → A) (a : ℂ)
    (point : maximalIdeal A = Ideal.span (Set.range fun i => x i - algebraMap ℂ A (cylinderPoint a i)))
    (I : Ideal (MvPolynomial (Fin 17) ℂ)) (component : ∀ p ∈ I, aeval x p = 0)
    (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I)
    (rows : RowsAtSection c x) : ringKrullDim A ≤ 3 := by
  have through := section_through_center c x (moving_normals_centered x a point)
  have angle : x 0 - algebraMap ℂ A a ∈ maximalIdeal A := by
    rw [point]
    simpa [cylinderPoint,cylinderPolynomials] using
      (Ideal.subset_span (Set.mem_range_self (f := fun i => x i - algebraMap ℂ A (cylinderPoint a i))
        (0 : Fin 17)))
  have radical : (sectionIdeal c x).radical = maximalIdeal A := by
    apply cut_radical_of_line_contact _ through cylinderPolynomials I x (x 0) a angle point.le
      component (section_normals_in_radical c x through rows)
    obtain ⟨b,hb⟩ := outside
    change ¬ ∀ p ∈ I, eval (cylinderPoint b) p = 0 at hb
    push_neg at hb
    exact ⟨b,hb⟩
  exact affine_three_cut_dimension _ _ _ radical

end Ericksen.AppendixJ
