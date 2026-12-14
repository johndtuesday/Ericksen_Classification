import AppendixJ.BracketLocality

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 270000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}

variable {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)

/-- Rational data for a projection by weight-one sections. Finiteness
here refers to the field extension. It does not say that a projective
morphism is finite or that traces preserve regular top forms. -/
structure BracketProjection (G : GenericSlice K Z) (m : ℕ) where
  f : Fin (m+1) → P
  weight : ∀ j, BracketSection (f j)
  nz : ∀ j, G.φ (f j) ≠ 0
  E : IntermediateField ℂ K
  t : Fin m → E
  ratio : ∀ i, (t i : K) = G.φ (f i.succ) / G.φ (f 0)
  independent : AlgebraicIndependent ℂ t
  generate : IntermediateField.adjoin ℂ (Set.range t) = ⊤
  finite : FiniteDimensional E K

variable (π : BracketProjection G A.dim)

theorem SliceFrames.projection_log :
    LogarithmicCoordinates (F.projectionCharts π.f π.nz Δ act) π.t Δ := by
  intro i j
  rw [show algebraMap π.E K (π.t i) = _ from π.ratio i]
  exact (F.differentials Δ act).chart_log π.nz i j

theorem SliceFrames.projection_det :
    (F.projectionCharts π.f π.nz Δ act).logVolume ≠ 0 := by
  letI := π.finite
  exact logVolume_nonzero π.generate Δ (fun i => G.φ (X (F.T.s i)))
    (F.dual_coordinates Δ act) (F.projection_log Δ act π)

/-- The remaining comparison concerns ordinary regular top forms
on the preimages of the coordinate opens, including ramification. -/
def SliceFrames.regularTrace : Prop :=
  RegularPush (F.projectionCharts π.f π.nz Δ act) π.t

theorem SliceFrames.volume_survives (reg : F.regularTrace Δ act π) :
    (F.projectionCharts π.f π.nz Δ act).volume ∉
      (F.projectionCharts π.f π.nz Δ act).extensions := by
  letI := π.finite
  exact chartVolume_survives π.independent (F.projection_det Δ act π) reg

/-- No weights, local differential bases, nonzero determinant or
linear functional are requested from the caller. -/
theorem SliceFrames.bracket_trace (cover : CoversPuncture Z) (reg : F.regularTrace Δ act π) :
    Nonempty (ScaleTrace F.atlas) :=
  scale_trace_of_charts (F.projectionLocality π.f π.weight π.nz cover Δ act)
    (F.volume_survives Δ act π reg)

theorem SliceFrames.bracket_top (cover : CoversPuncture Z) (reg : F.regularTrace Δ act π) :
    ScaleTop F.atlas := by
  obtain ⟨T⟩ := F.bracket_trace Δ act π cover reg
  exact scale_top_of_trace T

theorem SliceFrames.bracket_rank (cover : CoversPuncture Z) (reg : F.regularTrace Δ act π)
    {h : Fin 3 → K} (ranks : ScaleRanks F.atlas F.T.A h)
    (positive : 0 < (spatialRows F.T.A h).rank) :
    (spatialRows F.T.A h).rank ≤ 2 ∧
    ∃ p v : Fin 3 → K, F.T.A *ᵥ p = 0 ∧ h ⬝ᵥ p = 1 ∧ F.T.A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧
      v ≠ 0 ∧ ∀ a b : K, a • v + b • p = 0 → a = 0 ∧ b = 0 :=
  scale_two_generators (F.bracket_top Δ act π cover reg) ranks positive

/-- The higher-dimensional branch of the projective invariant package.
Only spatial rank two calls the separate intersection argument. -/
theorem SliceFrames.higher_invariants {S : Type} [CommRing S] (large : 2 ≤ A.dim)
    (cover : CoversPuncture Z) (reg : F.regularTrace Δ act π)
    (inter : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
      IntersectionInput S F.atlas F.T.A (verticalRow B G.φ.toRingHom G.p)) :
    Nonempty (ProjectiveInvariants S F Δ) := by
  obtain ⟨T⟩ := F.bracket_trace Δ act π cover reg
  exact ⟨⟨T,inter,fun _ dim => by omega⟩⟩

end Ericksen.AppendixJ
