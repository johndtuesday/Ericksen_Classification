import AppendixJ.ChartTraceTests

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} {unit : G.globalUnits}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  (F : SliceFrames A (G.cover unit)) (Δ : Fin A.dim → Derivation ℂ K K)
  (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
  (π : FiniteBracketMap G A.dim)
local notation "L" => Fin (A.dim+1)

/-- A test on one whole chart handles every omitted divisor except
possibly its own. -/
theorem SliceFrames.test_extension (cover : CoversPuncture Z) {p q : L} (hp : p ≠ q)
    (test : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p)
    {u : K} (hu : (F.projectionCharts π.f π.nz Δ act).extendsAt q u) :
    logarithmicPush π.E (F.projectionCharts π.f π.nz Δ act) u ∈ affineVolumes π.t q := by
  obtain ⟨N,h⟩ := F.overlap_volume Δ act π cover hp hu
  have reg := TraceTests.wedges π _ Δ test h
  rw [π.push_overlap] at reg
  exact overlap_ordinary π.independent.ne_zero hp N reg

/-- Two distinct pivots suffice, independently of the dimension. -/
theorem SliceFrames.two_chart_trace (cover : CoversPuncture Z) {p r : L} (ne : p ≠ r)
    (first : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p)
    (second : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ r) :
    F.regularTrace Δ act π.toBracketProjection := by
  intro q u hu
  by_cases e : p = q
  · subst q
    exact F.test_extension Δ act π cover ne.symm second hu
  · exact F.test_extension Δ act π cover e first hu

theorem SliceFrames.test_scale_trace (cover : CoversPuncture Z) {p r : L} (ne : p ≠ r)
    (first : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p)
    (second : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ r) :
    Nonempty (ScaleTrace F.atlas) :=
  F.bracket_trace Δ act π.toBracketProjection cover
    (F.two_chart_trace Δ act π cover ne first second)

theorem SliceFrames.test_top (cover : CoversPuncture Z) {p r : L} (ne : p ≠ r)
    (first : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p)
    (second : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ r) :
    ScaleTop F.atlas := by
  obtain ⟨T⟩ := F.test_scale_trace Δ act π cover ne first second
  exact scale_top_of_trace T

theorem SliceFrames.test_invariants {S : Type} [CommRing S] (large : 2 ≤ A.dim)
    (cover : CoversPuncture Z) {p r : L} (ne : p ≠ r)
    (first : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ p)
    (second : TraceTests π (F.projectionCharts π.f π.nz Δ act) Δ r)
    (inter : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
      IntersectionInput S F.atlas F.T.A (verticalRow B G.φ.toRingHom G.p)) :
    Nonempty (ProjectiveInvariants S F Δ) :=
  F.higher_invariants Δ act π.toBracketProjection large cover
    (F.two_chart_trace Δ act π cover ne first second) inter

end Ericksen.AppendixJ
