import ComponentContact
import AppendixJ.ClosedPointDimension
import AppendixJ.PointRestriction

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial IsLocalRing
attribute [local instance] RingHom.ker_isPrime

/-- Evaluation at any complex point of a closed subset in the seventeen
frame coordinates, including points where several components meet. -/
noncomputable def pointEvaluation (I : Ideal StateRing) (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus I) :
    (StateRing ⧸ I) →ₐ[ℂ] ℂ :=
  ⟨Ideal.Quotient.lift I (eval x) (fun p hp => hx p hp), fun z => by
    change eval x (C z) = z
    simp⟩

/-- Local dimension of the indicated closed subscheme in the paper coordinates. -/
noncomputable def pointDimension (I : Ideal StateRing) (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus I) :
    WithBot ℕ∞ := ringKrullDim (Localization.AtPrime (RingHom.ker (pointEvaluation I x hx)))

/-- A local bound at one closed point bounds its entire prime component. -/
theorem global_component_of_point {I : Ideal StateRing} [I.IsPrime] {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus I) (n : ℕ) (small : pointDimension I x hx ≤ n) :
    ringKrullDim (StateRing ⧸ I) ≤ n := by
  apply dimension_of_component_trdeg (K := ℂ) I n
  intro P hP
  rw [Ideal.minimalPrimes_eq_subsingleton_self,Set.mem_singleton_iff] at hP
  subst P
  exact affine_trdeg_of_closed_point (pointEvaluation I x hx) n small

/-- At every closed complex point, including a singular point, the
local dimension of an irreducible component equals its global dimension. -/
theorem point_dimension_eq_global {I : Ideal StateRing} [I.IsPrime] {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus I) : pointDimension I x hx = ringKrullDim (StateRing ⧸ I) := by
  apply le_antisymm (local_dimension_le_global _)
  change ringKrullDim (StateRing ⧸ I) ≤ pointDimension I x hx
  have nonneg : 0 ≤ pointDimension I x hx := ringKrullDim_nonneg_of_nontrivial
  generalize eq : pointDimension I x hx = m at nonneg ⊢
  induction m using WithBot.recBotCoe with
  | bot => simp at nonneg
  | coe m =>
    induction m using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact global_component_of_point hx n eq.le

/-- The local dimension on a component is bounded by that of any ambient
closed scheme containing it, evaluated at the very same point. -/
theorem point_dimension_mono {J I : Ideal StateRing} (inc : J ≤ I) {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus I) :
    pointDimension I x hx ≤ pointDimension J x (zeroLocus_anti_mono inc hx) := by
  let f := Ideal.Quotient.factor inc
  have eq : (RingHom.ker (pointEvaluation I x hx)).comap f =
      RingHom.ker (pointEvaluation J x (zeroLocus_anti_mono inc hx)) := by
    ext z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  unfold pointDimension
  have dim := local_dimension_of_surjection f (Ideal.Quotient.factor_surjective inc)
    (RingHom.ker (pointEvaluation I x hx))
  apply dim.trans_eq
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height ((RingHom.ker (pointEvaluation I x hx)).comap f)
    (Localization.AtPrime _), IsLocalization.AtPrime.ringKrullDim_eq_height
    (RingHom.ker (pointEvaluation J x (zeroLocus_anti_mono inc hx))) (Localization.AtPrime _), eq]

/-- An ambient local bound is equivalent to a global bound on every
minimal component through exactly that point, including at intersections. -/
theorem point_bound_iff_components (J : Ideal StateRing) (x : Fin 17 → ℂ)
    (hx : x ∈ zeroLocus J) (n : ℕ) : pointDimension J x hx ≤ n ↔
    ∀ I ∈ J.minimalPrimes, x ∈ zeroLocus I → ringKrullDim (StateRing ⧸ I) ≤ n := by
  constructor
  · intro small I hi hit
    haveI := hi.1.1
    exact global_component_of_point hit n ((point_dimension_mono hi.1.2 hit).trans small)
  · intro bounds
    apply local_dimension_of_components_through J (RingHom.ker (pointEvaluation J x hx)) n
    intro I hi inc
    apply bounds I hi
    intro p hp
    exact inc hp

/-- One point of small ambient local dimension separates the entire
cylinder line from each oversized component that might contain it. -/
theorem separating_cylinder_point {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes)
    (large : 3 < ringKrullDim (StateRing ⧸ I)) (b : ℂ)
    (onCone : cylinderPoint b ∈ zeroLocus (paperIdeal d))
    (small : pointDimension (paperIdeal d) (cylinderPoint b) onCone ≤ 3) :
    cylinderPoint b ∉ zeroLocus I := by
  intro hit
  haveI := component.1.1
  exact (not_le_of_gt large) ((point_dimension_eq_global hit).symm.le.trans
    ((point_dimension_mono component.1.2 hit).trans small))

/-- The cylinder incidence and closed-point tests have a precise consequence
for the actual (possibly reducible) paper ideal. The set C can include all
axial labels, endpoints and nonzero representatives. -/
theorem dimension_iff_test_on_incidence {d : V} (C : Set (Fin 17 → ℂ))
    (incidence : ∀ I ∈ (paperIdeal d).minimalPrimes, 3 < ringKrullDim (StateRing ⧸ I) →
      ∃ x ∈ C, x ∈ zeroLocus I) :
    ringKrullDim (StateRing ⧸ paperIdeal d) ≤ 3 ↔
    ∀ x ∈ C, ∀ hx : x ∈ zeroLocus (paperIdeal d), pointDimension (paperIdeal d) x hx ≤ 3 := by
  constructor
  · intro small x _ hx
    exact (local_dimension_le_global (RingHom.ker (pointEvaluation _ x hx))).trans small
  · intro tests
    apply dimension_of_component_trdeg (K := ℂ) _ 3
    intro I hi
    haveI := hi.1.1
    apply affine_domain_trdeg_bound _ 3
    by_contra hn
    have large := lt_of_not_ge hn
    obtain ⟨x,hC,hx⟩ := incidence I hi large
    exact (not_le_of_gt large) ((point_dimension_eq_global hx).symm.le.trans
      ((point_dimension_mono hi.1.2 hx).trans (tests x hC _)))

/-- Cylinder incidence and ambient local tests at each ordered product-one
spectrum. The geometric family is an explicit parameter. -/
def OrderedCylinderTests (C : V → Set (Fin 17 → ℂ)) : Prop :=
  ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
    (∀ I ∈ (paperIdeal d).minimalPrimes, 3 < ringKrullDim (StateRing ⧸ I) →
      ∃ x ∈ C d, x ∈ zeroLocus I) ∧
    (∀ x ∈ C d, ∀ hx : x ∈ zeroLocus (paperIdeal d), pointDimension (paperIdeal d) x hx ≤ 3)

/-- The ambient tests required by the incidence formulation may be
verified one component at a time in its own local ring. -/
theorem cylinder_tests_from_component_germs (C : V → Set (Fin 17 → ℂ))
    (geometry : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
      (∀ I ∈ (paperIdeal d).minimalPrimes, 3 < ringKrullDim (StateRing ⧸ I) →
        ∃ x ∈ C d, x ∈ zeroLocus I) ∧
      (∀ x ∈ C d, ∀ I ∈ (paperIdeal d).minimalPrimes, ∀ hit : x ∈ zeroLocus I,
        pointDimension I x hit ≤ 3)) : OrderedCylinderTests C := by
  intro d pos lo hi vol
  obtain ⟨inc,tests⟩ := geometry d pos lo hi vol
  refine ⟨inc, fun x mem hx => (point_bound_iff_components _ x hx 3).2 ?_⟩
  intro I component hit
  haveI := component.1.1
  exact global_component_of_point hit 3 (tests x mem I component hit)

/-- For one component, combine a small ambient test at angle b with
a relative component test at angle a. The ordinary calculation may use
the fact that b lies outside an oversized component. -/
theorem component_bound_from_two_angles {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (a b : ℂ)
    (hit : cylinderPoint a ∈ zeroLocus I) (onCone : cylinderPoint b ∈ zeroLocus (paperIdeal d))
    (small : pointDimension (paperIdeal d) (cylinderPoint b) onCone ≤ 3)
    (relative : cylinderPoint b ∉ zeroLocus I → pointDimension I (cylinderPoint a) hit ≤ 3) :
    ringKrullDim (StateRing ⧸ I) ≤ 3 := by
  haveI := component.1.1
  by_contra hn
  have outside := separating_cylinder_point component (lt_of_not_ge hn) b onCone small
  exact hn (global_component_of_point hit 3 (relative outside))

variable (I : Ideal StateRing) (a : ℂ) (h : cylinderPoint a ∈ zeroLocus I)
local notation "G" => Localization.AtPrime (RingHom.ker (cylinderEvaluation I a h))
local notation "K" => ordinaryCutIdeal I a h
local notation "B" => G ⧸ K

/-- The seven pivot equations and six square witnesses now bound the entire
component meeting the ordinary chart, even at a singular cylinder. -/
theorem ordinary_global_dimension_from_rows (d : V) (component : I ∈ (paperIdeal d).minimalPrimes)
    (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I)
    (M : Matrix (Fin 7) (Fin 7) B) (pivot : IsUnit M.det)
    (linearRows : ∀ i, (M.mulVec (cutDisplacements I a h ∘ ordinarySolvedSlots)) i ∈
      Ideal.span (Set.range (cutDisplacements I a h ∘ ordinaryFreeSlots)) ⊔
      (maximalIdeal G).map (Ideal.Quotient.mk K) * Ideal.span (Set.range (cutDisplacements I a h)))
    {k : ℕ} (Q : Fin k → MvPolynomial (Fin 6) ℂ) (hom : ∀ i, (Q i).IsHomogeneous 2)
    (quadraticRows : ∀ i, aeval (cutDisplacements I a h ∘ ordinaryFreeSlots) (Q i) ∈
      (maximalIdeal G).map (Ideal.Quotient.mk K) * Ideal.span (Set.range (cutDisplacements I a h))^2)
    (powers : PowerWitness (Set.range Q) (ordinaryReadings a) (fun _ => 2)) : ringKrullDim (StateRing ⧸ I) ≤ 3 := by
  haveI := component.1.1
  exact global_component_of_point h 3
    (ordinary_dimension_from_rows I a h d component outside M pivot linearRows Q hom quadraticRows powers)

end Ericksen.AppendixJ.Integration
