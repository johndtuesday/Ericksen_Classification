import FamilyReduction
import FamilyDimension
import AppendixJ.ProjectiveCurve

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I
variable {P : Ideal (StateRing ⧸ I)} (c : I ∈ (paperIdeal d).minimalPrimes)
  (F : PuncturedMinimal (liftedField c) (bracketClass I) P)
local notation "Z" => P.comap (Ideal.Quotient.mk I)

include F in
theorem family_cover_puncture (spec : Spectrum d) : CoversPuncture Z :=
  fun _ h nz => (family_projective_reading c F spec h nz).exists

include F in
theorem family_regular_constant (spec : Spectrum d) {K : Type} [Field K] [Algebra ℂ K]
    (G : GenericSlice K Z) (a : K) :
    (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) ↔ ∃ z : ℂ, algebraMap ℂ K z = a :=
  G.regular_everywhere_iff (family_cover_puncture c F spec) (family_grades c F) a

include F in
theorem family_global_units (spec : Spectrum d) {K : Type} [Field K] [Algebra ℂ K]
    (G : GenericSlice K Z) : G.globalUnits :=
  G.global_units (family_cover_puncture c F spec) (family_grades c F)

/-- Facts available to the remaining global arguments at the actual family.
In particular, the dimension used in the trace is the dimension of each
normalized chart, and the chosen differentials come from a field basis. -/
structure ProjectiveFacts {J : Ideal StateRing} {K : Type} [Field K] [Algebra ℂ K]
    {G : GenericSlice K J} {u : G.globalUnits} {C : ConeDifferential J (circuitColumns d)}
    (A : SliceFrames C (G.cover u)) (Δ : Fin C.dim → Derivation ℂ K K) : Prop where
  fractions : PolynomialFractions G.φ
  basis : IsTranscendenceBasis ℂ (fun i => G.φ (X (A.T.s i)))
  dual : ∀ i n, Δ i (G.φ (X n)) = A.T.H n i
  cone : ringKrullDim (StateRing ⧸ J) = ↑(C.dim + 1 : ℕ)
  charts : ∀ y : ProjectiveReading J,
    ringKrullDim (StateRing ⧸ RingHom.ker (G.localMap y.q)) = C.dim
  constant : ∀ a : K, (∀ y : ProjectiveReading J, a ∈ G.ring y.q y.x) ↔
    ∃ z : ℂ, algebraMap ℂ K z = a

/-- Trace and intersection laws and, in the moving curve case, the
residue laws. The implication receives the unit proof and the numerical
dimension equalities from the construction. -/
def ProjectiveLaws (d : V) (J : Ideal StateRing) [J.IsPrime] : Prop :=
  ∀ (E : IntermediateField ℂ (FractionRing (StateRing ⧸ J))) (G : GenericSlice E J)
    (u : G.globalUnits) (C : ConeDifferential J (circuitColumns d))
    (A : SliceFrames C (G.cover u)) (Δ : Fin C.dim → Derivation ℂ E E),
    ProjectiveFacts A Δ → ∃ (S : Type) (_ring : CommRing S), Nonempty (ProjectiveInvariants S A Δ)

def RemainingLaws (c : I ∈ (paperIdeal d).minimalPrimes)
    (F : PuncturedMinimal (liftedField c) (bracketClass I) P) : Prop :=
  letI : P.IsPrime := F.prime
  letI : (P.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
  ProjectiveLaws d Z

theorem family_laws_of_projective (spec : Spectrum d) (laws : RemainingLaws c F) :
    FamilyLaws c F := by
  haveI := F.prime
  haveI : (P.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
  intro E G generated
  have gen := fractions_of_generated E G.φ generated
  have u := family_global_units c F spec G
  refine ⟨u,fun C A => ?_⟩
  obtain ⟨Δ,h⟩ := slice_basis_derivations G C gen A.T
  have facts : ProjectiveFacts A Δ :=
    ⟨gen,slice_transcendence_basis G C gen A.T,h,cone_dimension_eq G C,
      fun y => chart_dimension_eq G C y.slice gen,family_regular_constant c F spec G⟩
  obtain ⟨S,s,⟨L⟩⟩ := laws E G u C A Δ facts
  exact ⟨S,s,⟨L.toSlice gen h⟩⟩

theorem paper_family_cylinder_projective (spec : Spectrum d) (large : 3 < ringKrullDim Q)
    (tests : CenterPivot I (d 0 / d 1) (d 2 / d 1)) (laws : RemainingLaws c F) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I :=
  paper_family_cylinder_from_slices c F spec large tests (family_laws_of_projective c F spec laws)

structure ProjectiveInputs (d : V) : Prop where
  center : ∀ I : Ideal StateRing, I ∈ (paperIdeal d).minimalPrimes →
    3 < ringKrullDim (StateRing ⧸ I) → CenterPivot I (d 0 / d 1) (d 2 / d 1)
  laws : ∀ I : Ideal StateRing, ∀ h : I ∈ (paperIdeal d).minimalPrimes,
    3 < ringKrullDim (StateRing ⧸ I) → ∀ P : Ideal (StateRing ⧸ I),
    ∀ f : PuncturedMinimal (liftedField h) (bracketClass I) P, RemainingLaws h f
  finite : ∀ m u, ∀ h : cylinderState m u 1 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3
  infinity : ∀ m, ∀ h : cylinderState m 1 0 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3

theorem ProjectiveInputs.toSlices (spec : Spectrum d) (data : ProjectiveInputs d) : SliceInputs d :=
  ⟨data.center,fun I h large P f => family_laws_of_projective h f spec (data.laws I h large P f),
    data.finite,data.infinity⟩

theorem paper_dimension_projective (spec : Spectrum d) (data : ProjectiveInputs d) :
    Frame.DimensionBound d :=
  paper_dimension_from_slices spec (data.toSlices spec)

theorem ordered_dimension_projective
    (data : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
      ProjectiveInputs d) :
    ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → Frame.DimensionBound d :=
  fun d pos lo hi vol =>
    paper_dimension_projective (decreasing_spectrum pos lo hi) (data d pos lo hi vol)

end Ericksen.AppendixJ.Integration
