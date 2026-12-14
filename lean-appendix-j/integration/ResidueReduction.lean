import ProjectiveReduction
import AppendixJ.LowDimensionTrace

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I
variable {P : Ideal (StateRing ⧸ I)} (c : I ∈ (paperIdeal d).minimalPrimes)
  (F : PuncturedMinimal (liftedField c) (bracketClass I) P)
local notation "Z" => P.comap (Ideal.Quotient.mk I)

/-- Only dimensions at least two occur in these geometric inputs.
The intersection identities are used only at spatial rank two. -/
def HigherLaws (d : V) (J : Ideal StateRing) [J.IsPrime] : Prop :=
  ∀ (E : IntermediateField ℂ (FractionRing (StateRing ⧸ J))) (G : GenericSlice E J)
    (u : G.globalUnits) (C : ConeDifferential J (circuitColumns d))
    (A : SliceFrames C (G.cover u)) (Δ : Fin C.dim → Derivation ℂ E E),
    ProjectiveFacts A Δ → 2 ≤ C.dim → Nonempty (ScaleTrace A.atlas) ∧
      ∃ (S : Type) (_ring : CommRing S), (spatialRows A.T.A
        (verticalRow (circuitColumns d) G.φ.toRingHom G.p)).rank = 2 →
        IntersectionInput S A.atlas A.T.A (verticalRow (circuitColumns d) G.φ.toRingHom G.p)

theorem projective_laws_of_higher {J : Ideal StateRing} [J.IsPrime]
    (cover : CoversPuncture J) (laws : HigherLaws d J) : ProjectiveLaws d J := by
  intro E G u C A Δ facts
  by_cases hi : 2 ≤ C.dim
  · obtain ⟨⟨trace⟩,S,r,inter⟩ := laws E G u C A Δ facts hi
    exact ⟨S,r,⟨⟨trace,inter,fun _ one => by omega⟩⟩⟩
  · exact ⟨ℤ,inferInstance,low_dimension_invariants A Δ (by omega) cover facts.fractions
      facts.dual facts.charts (fun a => (facts.constant a).mp)⟩

def HigherFamilyLaws (c : I ∈ (paperIdeal d).minimalPrimes)
    (F : PuncturedMinimal (liftedField c) (bracketClass I) P) : Prop :=
  letI : P.IsPrime := F.prime
  letI : (P.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
  HigherLaws d Z

theorem family_projective_of_higher (spec : Spectrum d) (laws : HigherFamilyLaws c F) :
    RemainingLaws c F := by
  haveI := F.prime
  haveI : (P.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
  exact projective_laws_of_higher (family_cover_puncture c F spec) laws

theorem paper_family_cylinder_higher (spec : Spectrum d) (large : 3 < ringKrullDim Q)
    (tests : CenterPivot I (d 0 / d 1) (d 2 / d 1)) (laws : HigherFamilyLaws c F) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I :=
  paper_family_cylinder_projective c F spec large tests (family_projective_of_higher c F spec laws)

include F in
/-- For a selected cone of dimension at most two there are no
trace, intersection or residue hypotheses in the incidence theorem. -/
theorem paper_family_cylinder_small (spec : Spectrum d) (large : 3 < ringKrullDim Q)
    (tests : CenterPivot I (d 0 / d 1) (d 2 / d 1))
    (small : ringKrullDim (StateRing ⧸ Z) ≤ 2) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I := by
  apply paper_family_cylinder_higher c F spec large tests
  intro E G u C A Δ facts hi
  rw [facts.cone] at small
  have le : C.dim + 1 ≤ 2 := by exact_mod_cast small
  omega

structure ResidueInputs (d : V) : Prop where
  center : ∀ I : Ideal StateRing, I ∈ (paperIdeal d).minimalPrimes →
    3 < ringKrullDim (StateRing ⧸ I) → CenterPivot I (d 0 / d 1) (d 2 / d 1)
  higher : ∀ I : Ideal StateRing, ∀ h : I ∈ (paperIdeal d).minimalPrimes,
    3 < ringKrullDim (StateRing ⧸ I) → ∀ P : Ideal (StateRing ⧸ I),
    ∀ f : PuncturedMinimal (liftedField h) (bracketClass I) P, HigherFamilyLaws h f
  finite : ∀ m u, ∀ h : cylinderState m u 1 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3
  infinity : ∀ m, ∀ h : cylinderState m 1 0 ∈ zeroLocus (paperIdeal d),
    pointDimension (paperIdeal d) _ h ≤ 3

theorem ResidueInputs.toProjective (spec : Spectrum d) (data : ResidueInputs d) : ProjectiveInputs d :=
  ⟨data.center,fun I h large P f => family_projective_of_higher h f spec (data.higher I h large P f),
    data.finite,data.infinity⟩

theorem paper_dimension_residues (spec : Spectrum d) (data : ResidueInputs d) :
    Frame.DimensionBound d :=
  paper_dimension_projective spec (data.toProjective spec)

theorem ordered_dimension_residues
    (data : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 →
      ResidueInputs d) :
    ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 → (∏ i, d i) = 1 → Frame.DimensionBound d :=
  fun d pos lo hi vol =>
    paper_dimension_residues (decreasing_spectrum pos lo hi) (data d pos lo hi vol)

end Ericksen.AppendixJ.Integration
