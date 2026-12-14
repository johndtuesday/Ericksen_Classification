import AppendixJ.CurveChartBound

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  [Z.IsPrime] (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) (fixed : FixedRanks Z B)

include F gen cover fixed

/-- All three inputs to the projective reduction follow from the
slice data. The intersection implication has an impossible premise. -/
theorem SliceFrames.projective_invariants
    (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j) :
    Nonempty (ProjectiveInvariants ℤ F Δ) := by
  obtain ⟨T⟩ := F.scale_trace_all Δ act gen cover
  refine ⟨⟨T,?_,?_⟩⟩
  · intro two large
    exact (F.large_not_two gen cover Δ act fixed large two).elim
  · intro _ one i
    exact ⟨projectiveResidues F gen one i (Δ i) (slice_direction_normalized F Δ act i)
      (G.charts_of_curve A gen one) (G.global_constant cover G.gradedCone)⟩

theorem SliceFrames.family_geometry :
    Nonempty (FamilyGeometry K (ProjectiveReading Z) ℤ Z B) := by
  obtain ⟨Δ,act⟩ := slice_basis_derivations G A gen F.T
  obtain ⟨H⟩ := F.projective_invariants gen cover fixed Δ act
  exact ⟨(H.toSlice gen act).geometry⟩

end Ericksen.AppendixJ
