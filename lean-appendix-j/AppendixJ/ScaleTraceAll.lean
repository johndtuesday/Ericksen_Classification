import AppendixJ.WedgeDuality
import AppendixJ.LowDimensionTrace

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)

theorem SliceFrames.regular_chart_tests (π : FiniteBracketMap G A.dim) (p : Fin (A.dim+1)) :
    TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p :=
  all_trace_tests π _ Δ (F.projection_log Δ act π.toBracketProjection)
    (F.projection_det Δ act π.toBracketProjection) p

theorem TraceReduction.all_pass {F : SliceFrames A (G.cover unit)}
    {Δ : Fin A.dim → Derivation ℂ K K} {act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j}
    (R : TraceReduction F Δ act) : R.passes :=
  ⟨R.first.iff_tests.mpr (F.regular_chart_tests Δ act R.map R.p),
    R.second.iff_tests.mpr (F.regular_chart_tests Δ act R.map R.r)⟩

theorem SliceFrames.regular_push (π : FiniteBracketMap G A.dim) (cover : CoversPuncture Z)
    (pos : 0 < A.dim) : F.regularTrace Δ act π.toBracketProjection := by
  let p : Fin (A.dim+1) := 0
  let r : Fin (A.dim+1) := ⟨1,by omega⟩
  have ne : p ≠ r := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  exact F.two_chart_trace Δ act π cover ne (F.regular_chart_tests Δ act π p)
    (F.regular_chart_tests Δ act π r)

variable [Z.IsPrime] (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z)
include Δ act gen cover

/-- The scale trace in every dimension. The point case is direct.
Every positive dimension uses the finite projection and the trace
of integral differential wedges. -/
theorem SliceFrames.scale_trace_all : Nonempty (ScaleTrace F.atlas) := by
  by_cases zero : A.dim = 0
  · obtain ⟨p⟩ := G.reading_nonempty cover
    exact ⟨pointTrace F.atlas zero p⟩
  obtain ⟨R⟩ := F.trace_reduction Δ act gen cover (by omega)
  exact R.trace cover R.all_pass

theorem SliceFrames.scale_top_all : ScaleTop F.atlas := by
  obtain ⟨T⟩ := F.scale_trace_all Δ act gen cover
  exact scale_top_of_trace T

theorem SliceFrames.two_generators_all {h : Fin 3 → K}
    (ranks : ScaleRanks F.atlas F.T.A h) (positive : 0 < (spatialRows F.T.A h).rank) :
    (spatialRows F.T.A h).rank ≤ 2 ∧
    ∃ p v : Fin 3 → K, F.T.A *ᵥ p = 0 ∧ h ⬝ᵥ p = 1 ∧ F.T.A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧
      v ≠ 0 ∧ ∀ a b : K, a • v + b • p = 0 → a = 0 ∧ b = 0 :=
  scale_two_generators (F.scale_top_all Δ act gen cover) ranks positive

theorem SliceFrames.higher_from_intersection {S : Type} [CommRing S] (large : 2 ≤ A.dim)
    (inter : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
      IntersectionInput S F.atlas F.T.A (verticalRow B G.φ.toRingHom G.p)) :
    Nonempty (ProjectiveInvariants S F Δ) := by
  obtain ⟨T⟩ := F.scale_trace_all Δ act gen cover
  exact ⟨⟨T,inter,fun _ dim => by omega⟩⟩

end Ericksen.AppendixJ
