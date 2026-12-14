import AppendixJ.ScaleTraceAll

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

theorem SliceFrames.no_negative_section (dim : 0 < A.dim) (u : K)
    (reg : ∀ x, (F.atlas.σ x)⁻¹ * u ∈ F.atlas.O x) : u = 0 :=
  scale_negative_section F.atlas (F.scale_top_all Δ act gen cover) dim u reg

variable (fixed : FixedRanks Z B)
include fixed

/-- Specialize the scale obstruction to any closed nonvertex state,
without prescribing a scale trace or an Euler lift. -/
theorem SliceFrames.state_rank {x : Fin 17 → ℂ} (hit : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (positive : 0 < (B.map (eval x)).rank) :
    (B.map (eval x)).rank ≤ 2 ∧ jetEuler x ∈ LinearMap.range (B.map (eval x)).mulVecLin := by
  obtain ⟨T⟩ := F.scale_trace_all Δ act gen cover
  obtain ⟨rk,_⟩ := scale_ranks_of_fibers F.T.immersion fixed F.fiber
  exact scale_at_state T rk (rank_comparison_of_immersion F.T.immersion (fixed x hit nx)) positive

theorem SliceFrames.family_generators (positive : 0 < srank) :
    srank ≤ 2 ∧
    ∃ p v : Fin 3 → K, F.T.A *ᵥ p = 0 ∧ vrow ⬝ᵥ p = 1 ∧ F.T.A *ᵥ v = 0 ∧ vrow ⬝ᵥ v = 0 ∧
      v ≠ 0 ∧ ∀ a b : K, a • v + b • p = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨rk,_⟩ := scale_ranks_of_fibers F.T.immersion fixed F.fiber
  exact F.two_generators_all Δ act gen cover rk positive

theorem SliceFrames.one_motion_direction (two : srank = 2) :
    F.T.A.rank = 1 ∧ Nonempty (ScaleFlag F.atlas F.T.A vrow) := by
  obtain ⟨_,p,_,hp,ep,_⟩ := F.family_generators Δ act gen cover fixed (by omega)
  have d : F.T.A.rank + 1 = 2 := (augmented_rank F.T.A vrow).symm.trans
    (((euler_rank_test _ _).mp (spatial_rows_lift hp ep)).trans two)
  obtain ⟨_,pivots⟩ := scale_ranks_of_fibers F.T.immersion fixed F.fiber
  exact ⟨by omega,build_scale_flag (by omega) (pivots two)⟩

/-- The precise remaining use of the second-degree intersection law. -/
theorem SliceFrames.curve_of_intersection {S : Type} [CommRing S] (two : srank = 2)
    (inter : IntersectionInput S F.atlas F.T.A vrow) : A.dim = 1 := by
  obtain ⟨_,⟨C⟩⟩ := F.one_motion_direction Δ act gen cover fixed two
  exact flag_dimension (F.scale_top_all Δ act gen cover) C inter

theorem SliceFrames.rank_one_above_curve {S : Type} [CommRing S] (large : 2 ≤ A.dim)
    (inter : srank = 2 → IntersectionInput S F.atlas F.T.A vrow)
    {x : Fin 17 → ℂ} (hit : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (positive : 0 < (B.map (eval x)).rank) :
    (B.map (eval x)).rank = 1 ∧ jetEuler x ∈ LinearMap.range (B.map (eval x)).mulVecLin := by
  obtain ⟨lo,lift⟩ := F.state_rank Δ act gen cover fixed hit nx positive
  refine ⟨?_,lift⟩
  by_contra ne
  have two : srank = 2 := (rank_comparison_of_immersion F.T.immersion
    (fixed x hit nx)).spatial.symm.trans (by omega)
  have := F.curve_of_intersection Δ act gen cover fixed two (inter two)
  omega

end Ericksen.AppendixJ
