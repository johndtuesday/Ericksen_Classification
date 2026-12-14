import AppendixJ.CollisionQuartics
import AppendixJ.SectionComponent

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial

/-- Fixed-angle input on the seven free slots. The estimates have orders
two and four respectively. No quadratic condition on the residual plane
is assumed. -/
def CollisionRows {B : Type*} [CommRing B] [Algebra ℂ B] (a : ℂ)
    (z : Fin 17 → B) (m : Ideal B) : Prop :=
  let J := Ideal.span (Set.range z)
  let y := z ∘ collisionSlots.free
  (∃ M : Matrix (Fin 7) (Fin 7) B, IsUnit M.det ∧
    ∀ i, M.mulVec (z ∘ collisionSlots.solved) i ∈ Ideal.span (Set.range y) ⊔ m * J) ∧
  ∃ Q f g k, CollisionIdentities a Q f g k ∧
    (∀ p ∈ Q, p.IsHomogeneous 2 ∧ aeval y p ∈ m * J^2) ∧
    (∀ p ∈ ({f,g,k} : Set _), p.IsHomogeneous 4 ∧ aeval y p ∈ m * J^4)

theorem collision_transverse_nilpotent {B : Type*} [CommRing B] [Algebra ℂ B]
    [IsLocalRing B] [IsNoetherianRing B] {u : ℝ} (hu : 0 < u) {a : ℂ}
    (ua : (u : ℂ)*a^2 = -1) (z : Fin 17 → B)
    (angle : z 0 = 0) (scale : z 1 = 0) (cut : z 4 = 0)
    (rows : CollisionRows a z (maximalIdeal B)) :
    IsNilpotent (Ideal.span (Set.range z)) := by
  obtain ⟨⟨M,unit,linear⟩,Q,f,g,k,cert,quad,quart⟩ := rows
  have gen := section_free_generate collisionSlots z angle scale
    (by simp [measurement,collisionSlots,cut]) (by simp [measurement,collisionSlots,angle])
    M unit linear
  apply normal_nilpotent_of_homogeneous_rows _ _ gen (Q ∪ {f,g,k}) _ (collision_no_direction hu ua cert)
  rintro p (hp | hp)
  · exact ⟨2,quad p hp⟩
  · exact ⟨4,quart p hp⟩

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]

/-- Here z is centered at the fixed point. The first two equations fix
the angle and the scale. Only the third is a transverse measurement. -/
def collisionIdeal (z : Fin 17 → A) : Ideal A := Ideal.span {z 0,z 1,z 4}

def FixedCollisionData (a : ℂ) (z : Fin 17 → A) : Prop :=
  let q := Ideal.Quotient.mk (collisionIdeal z)
  CollisionRows a (q ∘ z) ((maximalIdeal A).map q)

theorem collision_local_bound [IsNoetherianRing A] {u : ℝ} (hu : 0 < u) {a : ℂ}
    (ua : (u : ℂ)*a^2 = -1) (z : Fin 17 → A) (point : maximalIdeal A = Ideal.span (Set.range z))
    (rows : FixedCollisionData a z) : ringKrullDim A ≤ 3 := by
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
  change CollisionRows a (q ∘ z) ((maximalIdeal A).map q) at rows
  rw [image] at rows
  have zero (i : Fin 17) (hi : z i ∈ ({z 0,z 1,z 4} : Set A)) : (q ∘ z) i = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hi)
  obtain ⟨e,he⟩ := collision_transverse_nilpotent hu ua (q ∘ z)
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

/-- Unlike the relative test, the collision test needs no separating
point on the line. It uses the fixed-angle quartics where available. -/
theorem collision_component_bound (I : Ideal R) [I.IsPrime] {u : ℝ} (hu : 0 < u)
    (a : ℂ) (ua : (u : ℂ)*a^2 = -1) (h : cylinderPoint a ∈ zeroLocus I)
    (rows : FixedCollisionData a (fun i => sectionCoordinates I a h i -
      algebraMap ℂ _ (cylinderPoint a i))) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  let G := Localization.AtPrime (RingHom.ker (sectionEvaluation I a h))
  haveI : IsNoetherianRing G := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a h)).primeCompl _ inferInstance
  have small := collision_local_bound hu ua _ (section_point_generators I a h) rows
  simpa using affine_trdeg_of_closed_point (sectionEvaluation I a h) 3 (by simpa using small)

end Ericksen.AppendixJ
