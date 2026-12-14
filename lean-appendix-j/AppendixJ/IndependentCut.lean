import AppendixJ.OrdinaryPlane
import AppendixJ.SectionComponent

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

/-- Fixed-angle input on the seven free slots. The estimates have orders
two and three for the conic and corrected cubic, respectively. -/
def IndependentRows {B : Type*} [CommRing B] [Algebra ℂ B] (U : FixedAngleInput) (a : ℂ)
    (z : Fin 17 → B) (m : Ideal B) : Prop :=
  let J := Ideal.span (Set.range z)
  let y := z ∘ collisionSlots.free
  (∃ M : Matrix (Fin 7) (Fin 7) B, IsUnit M.det ∧
    ∀ i, M.mulVec (z ∘ collisionSlots.solved) i ∈ Ideal.span (Set.range y) ⊔ m * J) ∧
  ∃ Q f g, TiltIdentities U a Q f g ∧
    (∀ p ∈ Q ∪ {f}, p.IsHomogeneous 2 ∧ aeval y p ∈ m * J^2) ∧
    g.IsHomogeneous 3 ∧ aeval y g ∈ m * J^3

theorem independent_nilpotent {B : Type*} [CommRing B] [Algebra ℂ B]
    [IsLocalRing B] [IsNoetherianRing B] {U : FixedAngleInput} {a : ℂ}
    (iso : TiltIsolation U a) (z : Fin 17 → B)
    (angle : z 0 = 0) (scale : z 1 = 0) (cut : z 4 = 0)
    (rows : IndependentRows U a z (maximalIdeal B)) :
    IsNilpotent (Ideal.span (Set.range z)) := by
  obtain ⟨⟨M,unit,linear⟩,Q,f,g,cert,quad,cubic⟩ := rows
  have gen := section_free_generate collisionSlots z angle scale
    (by simp [measurement,collisionSlots,cut]) (by simp [measurement,collisionSlots,angle])
    M unit linear
  apply normal_nilpotent_of_homogeneous_rows _ _ gen (Q ∪ {f,g}) _ (independent_no_direction iso cert)
  rintro p (hp | rfl | rfl)
  · exact ⟨2,quad p (Or.inl hp)⟩
  · exact ⟨2,quad _ (Or.inr rfl)⟩
  · exact ⟨3,cubic⟩

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]

def IndependentCut (U : FixedAngleInput) (a : ℂ) (z : Fin 17 → A) : Prop :=
  let q := Ideal.Quotient.mk (collisionIdeal z)
  IndependentRows U a (q ∘ z) ((maximalIdeal A).map q)

theorem independent_local_bound [IsNoetherianRing A] {U : FixedAngleInput} {a : ℂ}
    (iso : TiltIsolation U a) (z : Fin 17 → A) (point : maximalIdeal A = Ideal.span (Set.range z))
    (rows : IndependentCut U a z) : ringKrullDim A ≤ 3 := by
  let K := collisionIdeal z
  let B := A ⧸ K
  let q := Ideal.Quotient.mk K
  have through : K ≤ maximalIdeal A := by
    rw [point]
    apply Ideal.span_mono
    rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  haveI : Nontrivial B := Ideal.Quotient.nontrivial
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top through)
  letI := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have contract : (maximalIdeal B).comap q = maximalIdeal A :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
  have image : (maximalIdeal A).map q = maximalIdeal B := by
    rw [← contract, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  change IndependentRows U a (q ∘ z) ((maximalIdeal A).map q) at rows
  rw [image] at rows
  have zero (i : Fin 17) (hi : z i ∈ ({z 0,z 1,z 4} : Set A)) : (q ∘ z) i = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hi)
  obtain ⟨e,he⟩ := independent_nilpotent iso (q ∘ z)
    (zero 0 (by simp)) (zero 1 (by simp)) (zero 4 (by simp)) rows
  apply affine_three_cut_dimension (z 0) (z 1) (z 4)
  apply le_antisymm ((inferInstance : (maximalIdeal A).IsPrime).radical_le_iff.mpr through)
  rw [point]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_pow]
  have mem := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := q ∘ z) i)) e
  rw [he] at mem
  exact mem

attribute [local instance] RingHom.ker_isPrime
local notation "R" => MvPolynomial (Fin 17) ℂ

/-- At a good angle the independent cut bounds the entire prime component.
It does not require a missing point of the line. -/
theorem independent_component_bound (I : Ideal R) [I.IsPrime] {U : FixedAngleInput}
    {a : ℂ} (iso : TiltIsolation U a) (h : cylinderPoint a ∈ zeroLocus I)
    (rows : IndependentCut U a (fun i => sectionCoordinates I a h i -
      algebraMap ℂ _ (cylinderPoint a i))) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  let G := Localization.AtPrime (RingHom.ker (sectionEvaluation I a h))
  haveI : IsNoetherianRing G := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a h)).primeCompl _ inferInstance
  have small := independent_local_bound iso _ (section_point_generators I a h) rows
  simpa using affine_trdeg_of_closed_point (sectionEvaluation I a h) 3 (by simpa using small)

/-- The coefficient identities are required only where their denominators
are defined, and only if that point actually belongs to the component. -/
def IndependentData (I : Ideal R) : Prop :=
  ∃ U : FixedAngleInput, ∀ a : ℂ, a ≠ 0 → U.pivots.eval a ≠ 0 → U.denominator.eval a ≠ 0 →
    ∀ h : cylinderPoint a ∈ zeroLocus I, IndependentCut U a
      (fun i => sectionCoordinates I a h i - algebraMap ℂ _ (cylinderPoint a i))

theorem independent_outside {I : Ideal R} [I.IsPrime] (large : 3 < Algebra.trdeg ℂ (R ⧸ I))
    (input : IndependentData I) : ∃ a : ℂ, cylinderPoint a ∉ zeroLocus I := by
  obtain ⟨U,rows⟩ := input
  obtain ⟨a,n,p,d,iso⟩ := ordinary_point_at_fixed_spectrum U
  exact ⟨a,fun h => (not_le_of_gt large)
    (independent_component_bound I (U := U) iso h (rows a n p d h))⟩

end Ericksen.AppendixJ
