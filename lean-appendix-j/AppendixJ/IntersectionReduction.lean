import AppendixJ.FamilyRank

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)

variable [Z.IsPrime] (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z)
include Δ act gen cover
local notation "vrow" => verticalRow B G.φ.toRingHom G.p
local notation "srank" => Matrix.rank (spatialRows F.T.A vrow)

/-- Supply the trace conjunct of the higher-dimensional adapter
using the same slice, columns and derivations as the intersection law. -/
theorem SliceFrames.higher_trace_and_intersection
    (inter : ∃ (S : Type) (_ring : CommRing S), srank = 2 →
      IntersectionInput S F.atlas F.T.A vrow) :
    Nonempty (ScaleTrace F.atlas) ∧
      ∃ (S : Type) (_ring : CommRing S), srank = 2 → IntersectionInput S F.atlas F.T.A vrow :=
  ⟨F.scale_trace_all Δ act gen cover,inter⟩

variable (dim : ∀ y : ProjectiveReading Z, ringKrullDim (P ⧸ RingHom.ker (G.localMap y.q)) = A.dim)
  (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
    ∃ c : ℂ, algebraMap ℂ K c = a)
include dim constant

/-- Assemble the projective hypotheses with one outstanding geometric
input, used only in dimension at least two and spatial rank two. -/
theorem SliceFrames.invariants_of_intersection
    (inter : 2 ≤ A.dim → srank = 2 →
      ∃ (S : Type) (_ring : CommRing S), IntersectionInput S F.atlas F.T.A vrow) :
    ∃ (S : Type) (_ring : CommRing S), Nonempty (ProjectiveInvariants S F Δ) := by
  by_cases large : 2 ≤ A.dim
  · by_cases two : srank = 2
    · obtain ⟨S,r,h⟩ := inter large two
      exact ⟨S,r,F.higher_from_intersection Δ act gen cover large (fun _ => h)⟩
    exact ⟨ℤ,inferInstance,F.higher_from_intersection Δ act gen cover large
      (fun e => (two e).elim)⟩
  exact ⟨ℤ,inferInstance,low_dimension_invariants F Δ (by omega) cover gen act dim constant⟩

theorem SliceFrames.geometry_of_intersection
    (inter : 2 ≤ A.dim → srank = 2 →
      ∃ (S : Type) (_ring : CommRing S), IntersectionInput S F.atlas F.T.A vrow) :
    ∃ (S : Type) (_ring : CommRing S), Nonempty (FamilyGeometry K (ProjectiveReading Z) S Z B) := by
  obtain ⟨S,r,⟨H⟩⟩ := F.invariants_of_intersection Δ act gen cover dim constant inter
  exact ⟨S,r,⟨(H.toSlice gen act).geometry⟩⟩

end Ericksen.AppendixJ
