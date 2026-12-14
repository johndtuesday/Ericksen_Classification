import AppendixJ.PoleTests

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
local notation "L" => Fin (A.dim+1)

/-- The projection and both lists of possible poles come from the
generic slice. This record contains no hypothesis that the tests pass. -/
structure TraceReduction where
  map : FiniteBracketMap G A.dim
  p : L
  r : L
  distinct : p ≠ r
  first : PolePlan map (F.projectionCharts map.f map.nz Δ act) Δ p
  second : PolePlan map (F.projectionCharts map.f map.nz Δ act) Δ r

theorem SliceFrames.trace_reduction [Z.IsPrime] (gen : PolynomialFractions G.φ)
    (cover : CoversPuncture Z) (pos : 0 < A.dim) : Nonempty (TraceReduction F Δ act) := by
  obtain ⟨π⟩ := finite_bracket_projection A gen cover
  let p : L := 0
  let r : L := ⟨1,by omega⟩
  have ne : p ≠ r := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let C := F.projectionCharts π.f π.nz Δ act
  obtain ⟨D⟩ := pole_plan π C Δ gen p
  obtain ⟨H⟩ := pole_plan π C Δ gen r
  exact ⟨⟨π,p,r,ne,D,H⟩⟩

variable {F Δ act} (R : TraceReduction F Δ act)

def TraceReduction.passes : Prop := R.first.passes ∧ R.second.passes

theorem TraceReduction.regular (cover : CoversPuncture Z) (h : R.passes) :
    F.regularTrace Δ act R.map.toBracketProjection := by
  exact F.two_chart_trace Δ act R.map cover R.distinct
    (R.first.iff_tests.mp h.1) (R.second.iff_tests.mp h.2)

theorem TraceReduction.trace (cover : CoversPuncture Z) (h : R.passes) :
    Nonempty (ScaleTrace F.atlas) :=
  F.bracket_trace Δ act R.map.toBracketProjection cover (R.regular cover h)

theorem TraceReduction.top (cover : CoversPuncture Z) (h : R.passes) :
    ScaleTop F.atlas :=
  F.bracket_top Δ act R.map.toBracketProjection cover (R.regular cover h)

theorem TraceReduction.invariants {S : Type} [CommRing S] (large : 2 ≤ A.dim)
    (cover : CoversPuncture Z) (h : R.passes)
    (inter : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
      IntersectionInput S F.atlas F.T.A (verticalRow B G.φ.toRingHom G.p)) :
    Nonempty (ProjectiveInvariants S F Δ) :=
  F.higher_invariants Δ act R.map.toBracketProjection large cover (R.regular cover h) inter

end Ericksen.AppendixJ
