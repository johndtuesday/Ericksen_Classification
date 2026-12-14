import SpatialRank
import ClosedPointContact
import AppendixJ.MinorRank
import Mathlib.RingTheory.Nullstellensatz

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial Matrix

section Families
variable {R H B : Type*} [CommRing R] [Algebra ℂ R]

/-- The defining ideal is preserved by each indicated field. -/
def StableIdeal (D : H → Derivation ℂ R R) (P : Ideal R) : Prop :=
  ∀ i x, x ∈ P → D i x ∈ P

/-- The order on defining ideals reverses the inclusion of closed families.
At least one bracket survives, with no choice of a preferred chart. -/
structure PuncturedMinimal (D : H → Derivation ℂ R R) (br : B → R) (P : Ideal R) : Prop where
  prime : P.IsPrime
  stable : StableIdeal D P
  avoids : ∃ j, br j ∉ P
  maximal : ∀ T : Ideal R, P ≤ T → T.IsPrime → StableIdeal D T → (∃ j, br j ∉ T) → T = P

variable [IsNoetherianRing R] (D : H → Derivation ℂ R R) (br : B → R)

/-- Noetherianity chooses a minimal irreducible invariant family that
meets the union of all the bracket charts. -/
theorem exists_punctured_minimal [IsDomain R] (nonzero : ∃ j, br j ≠ 0) :
    ∃ P, PuncturedMinimal D br P := by
  let S : Set (Ideal R) := {P | P.IsPrime ∧ StableIdeal D P ∧ ∃ j, br j ∉ P}
  have start : (⊥ : Ideal R) ∈ S := by
    refine ⟨Ideal.bot_prime,?_,?_⟩
    · intro i x hx
      simp_all
    · simpa using nonzero
  obtain ⟨P,inside,maximal⟩ := wellFounded_gt.has_min S ⟨⊥,start⟩
  exact ⟨P,inside.1,inside.2.1,inside.2.2,fun T sub prime stable avoids =>
    (eq_of_le_of_not_lt sub (maximal T ⟨prime,stable,avoids⟩)).symm⟩

omit [IsNoetherianRing R] in
private theorem stable_sup {P J : Ideal R} (hp : StableIdeal D P) (hj : StableIdeal D J) :
    StableIdeal D (P ⊔ J) := by
  intro i x hx
  obtain ⟨p,memP,q,memJ,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact (P ⊔ J).add_mem ((show P ≤ P ⊔ J from le_sup_left) (hp i p memP))
    ((show J ≤ P ⊔ J from le_sup_right) (hj i q memJ))

/-- If a differential ideal vanishes at one nonvertex point of a minimal
family, it vanishes throughout it. A minimal prime through that point
supplies a differential prime even if the intersection is reducible. -/
theorem stable_ideal_fills {P J : Ideal R} (family : PuncturedMinimal D br P)
    (stable : StableIdeal D J) (φ : R →+* ℂ) (onFamily : P ≤ RingHom.ker φ)
    (offVertex : ∃ j, φ (br j) ≠ 0) (vanishes : J ≤ RingHom.ker φ) : J ≤ P := by
  haveI primeKer := RingHom.ker_isPrime φ
  have incl := primeKer.radical_le_iff.2 (sup_le onFamily vanishes)
  obtain ⟨T,minimal,through⟩ := Ideal.exists_minimalPrimes_le incl
  have rad : StableIdeal D (P ⊔ J).radical := fun i _ hx =>
    differential_radical_stable (D i) _ (stable_sup D family.stable stable i) hx
  have primeStable : StableIdeal D T := fun i _ hx =>
    differential_component_stable (D i) (Ideal.radical_isRadical _) (rad i) minimal hx
  obtain ⟨j,nz⟩ := offVertex
  have lift : P ⊔ J ≤ T := Ideal.le_radical.trans minimal.1.2
  have eq := family.maximal T (le_sup_left.trans lift) minimal.1.1 primeStable
    ⟨j,fun mem => nz (through mem)⟩
  exact (le_sup_right.trans lift).trans eq.le

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Algebra ℂ R] [IsNoetherianRing R] [Fintype m] [Fintype n] in
/-- Evaluation of the rank ideal is exactly the vanishing test for all
numerical minors of that order. -/
theorem minor_kernel_iff (A : Matrix m n R) (φ : R →+* ℂ) (k : ℕ) :
    minorIdeal A k ≤ RingHom.ker φ ↔
    ∀ (r : Fin k → m) (c : Fin k → n), ((A.map φ).submatrix r c).det = 0 := by
  have comm (r : Fin k → m) (c : Fin k → n) :
      φ (A.submatrix r c).det = ((A.map φ).submatrix r c).det := φ.map_det _
  constructor
  · intro incl r c
    exact (comm r c).symm.trans (incl (selected_minor_mem A r c))
  · intro vanish
    apply Ideal.span_le.mpr
    rintro _ ⟨r,c,rfl⟩
    exact (comm r c).trans (vanish r c)

/-- On a punctured minimal invariant family the numerical rank is constant
whenever each determinantal ideal is preserved by the indicated fields. -/
theorem rank_constant_of_stable_minors {P : Ideal R} (family : PuncturedMinimal D br P)
    (A : Matrix m n R) (stable : ∀ k, StableIdeal D (minorIdeal A k))
    (φ ψ : R →+* ℂ) (p : P ≤ RingHom.ker φ) (q : P ≤ RingHom.ker ψ)
    (np : ∃ j, φ (br j) ≠ 0) (nq : ∃ j, ψ (br j) ≠ 0) :
    (A.map φ).rank = (A.map ψ).rank := by
  apply rank_eq_of_minor_orders
  intro k
  rw [← minor_kernel_iff,← minor_kernel_iff]
  exact ⟨fun h => (stable_ideal_fills D br family (stable k) φ p np h).trans q,
    fun h => (stable_ideal_fills D br family (stable k) ψ q nq h).trans p⟩

end Families

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I

/-- The weight-one readings in the component coordinate ring. -/
noncomputable def bracketClass (I : Ideal StateRing) (j : Fin 9) : StateRing ⧸ I :=
  Ideal.Quotient.mk I (X (into17 (into15 j)))

/-- The prime selected by ideal maximality has an actual closed complex
point with a nonzero bracket. This rules out an empty punctured family. -/
theorem closed_point_off_vertex {P : Ideal Q} (prime : P.IsPrime)
    (avoids : ∃ j, bracketClass I j ∉ P) :
    ∃ (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus I), P ≤ RingHom.ker (pointEvaluation I x hx) ∧
      ∃ j : Fin 9, x (into17 (into15 j)) ≠ 0 := by
  obtain ⟨j,out⟩ := avoids
  let T := P.comap (Ideal.Quotient.mk I)
  haveI : T.IsPrime := Ideal.comap_isPrime _ _
  have coord : X (R := ℂ) (into17 (into15 j)) ∉ T := out
  rw [← IsPrime.vanishingIdeal_zeroLocus T] at coord
  change ¬ ∀ x ∈ zeroLocus T, eval x (X (into17 (into15 j))) = 0 at coord
  push_neg at coord
  obtain ⟨x,hx,nz⟩ := coord
  have base : I ≤ T := fun p hp => by
    change Ideal.Quotient.mk I p ∈ P
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  refine ⟨x,zeroLocus_anti_mono base hx,?_,j,by simpa using nz⟩
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hx p hz

/-- A positive-dimensional prime component cannot be supported at the vertex.
The complex Nullstellensatz would otherwise identify its ideal with the
maximal ideal of evaluation at zero. -/
theorem positive_component_has_nonvertex (prime : I.IsPrime)
    (positive : 0 < ringKrullDim Q) : ∃ x ∈ zeroLocus I, x ≠ 0 := by
  classical
  by_contra! onlyVertex
  let ev := eval (0 : Fin 17 → ℂ)
  have maximal : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev (fun z => ⟨C z,by simp [ev]⟩)
  have incl : RingHom.ker ev ≤ I := by
    intro p hp
    rw [← IsPrime.vanishingIdeal_zeroLocus I]
    intro x hx
    rw [onlyVertex x hx]
    exact hp
  haveI : I.IsMaximal := maximal.eq_of_le prime.ne_top incl ▸ maximal
  letI := Ideal.Quotient.field I
  exact (ne_of_gt positive) (ringKrullDim_eq_zero_of_field Q)

/-- On every component with a nonvertex point there is a minimal invariant
prime with a nonvertex closed complex point. At any two such points of
this family the three spatial columns have equal rank, and the four
spatial and Euler columns have equal rank. -/
theorem component_minimal_family_ranks (component : I ∈ (paperIdeal d).minimalPrimes)
    (spec : Spectrum d) {x₀ : Fin 17 → ℂ} (hx₀ : x₀ ∈ zeroLocus I) (nz₀ : x₀ ≠ 0) :
    ∃ P : Ideal Q, PuncturedMinimal (liftedField component) (bracketClass I) P ∧
      (∃ (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus I), P ≤ RingHom.ker (pointEvaluation I x hx) ∧
        ∃ j : Fin 9, x (into17 (into15 j)) ≠ 0) ∧
      ∀ (φ ψ : Q →ₐ[ℂ] ℂ), P ≤ RingHom.ker φ → P ≤ RingHom.ker ψ →
        (∃ j, φ (bracketClass I j) ≠ 0) → (∃ j, ψ (bracketClass I j) ≠ 0) →
        ((spatialMatrix component).map φ).rank = ((spatialMatrix component).map ψ).rank ∧
        ((spatialEulerMatrix component).map φ).rank = ((spatialEulerMatrix component).map ψ).rank := by
  haveI := component.1.1
  obtain ⟨j,nz⟩ := exists_bracket_pivot spec (zeroLocus_anti_mono component.1.2 hx₀) nz₀
  have nonzero : bracketClass I j ≠ 0 := by
    intro eq
    exact nz (by simpa using hx₀ _ (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  obtain ⟨P,family⟩ := exists_punctured_minimal (liftedField component) (bracketClass I) ⟨j,nonzero⟩
  refine ⟨P,family,closed_point_off_vertex family.prime family.avoids,?_⟩
  intro φ ψ hp hq np nq
  exact ⟨rank_constant_of_stable_minors _ _ family _
      (fun k i _ hx => spatial_minor_differential component i k hx) φ ψ hp hq np nq,
    rank_constant_of_stable_minors _ _ family _
      (fun k i _ hx => augmented_minor_differential component i k hx) φ ψ hp hq np nq⟩

end Ericksen.AppendixJ.Integration
