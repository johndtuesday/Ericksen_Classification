import AppendixJ.GradedTransport

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {Z : Ideal P} [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P}

/-- The selected prime must have a bracket off the vertex and the
brackets must cover every nonvertex point. -/
def BracketCover (Z : Ideal P) : Prop :=
  ∀ x ∈ zeroLocus Z, x ≠ 0 → ∃ i, cylinderWeight i = 1 ∧ x i ≠ 0

theorem GradedCone.generated_slice (graded : GradedCone Z)
    {x : Fin 17 → ℂ} (hit : x ∈ zeroLocus Z) (nx : x ≠ 0) (brackets : BracketCover Z) :
    ∃ (E : IntermediateField ℂ (FractionRing (P ⧸ Z))) (G : GenericSlice E Z),
      PolynomialFractions G.φ := by
  obtain ⟨i,wt,ne⟩ := brackets x hit nx
  have nz : X i ∉ Z := fun h => ne (by simpa using hit (X i) h)
  obtain ⟨G⟩ := generic_slice_of_prime Z i wt nz (fun φ hz t _ => graded.orbit_closed φ t hz)
  obtain ⟨E,H,gen,eq,_⟩ := shrink_generic_slice G
  refine ⟨E,H,fractions_of_generated E H.φ ?_⟩
  change E = IntermediateField.adjoin ℂ (Set.range fun i => E.val.comp H.φ (X i))
  rwa [eq]

omit [Z.IsPrime] in
theorem GenericSlice.puncture_of_brackets {K : Type} [Field K] [Algebra ℂ K]
    (G : GenericSlice K Z) (brackets : BracketCover Z) : CoversPuncture Z :=
  fun x hx nx => projective_reading_exists (fun t y hy => G.closed_scale y hy t)
    hx (brackets x hx nx)

/-- Start with the polynomial data of a prime cone. Construct the
function field, atlas, tangent frames, derivations, trace, and curve
data internally. No geometric law is assumed on the normalized charts. -/
theorem GradedCone.family_geometry (graded : GradedCone Z) (A : ConeDifferential Z B)
    (wt : ColumnWeights B) (fixed : FixedRanks Z B) (brackets : BracketCover Z)
    {x : Fin 17 → ℂ} (hit : x ∈ zeroLocus Z) (nx : x ≠ 0) :
    ∃ (E : IntermediateField ℂ (FractionRing (P ⧸ Z))),
      Nonempty (FamilyGeometry E (ProjectiveReading Z) ℤ Z B) := by
  obtain ⟨E,G,gen⟩ := graded.generated_slice hit nx brackets
  have cover := G.puncture_of_brackets brackets
  let U := G.cover (G.global_units cover graded)
  obtain ⟨F⟩ := slice_frames_exist U A
    (fun y => graded.change_of_frame G.φ _ G.point.hit A wt (U.nz y))
  exact ⟨E,F.family_geometry gen cover fixed⟩

end Ericksen.AppendixJ
