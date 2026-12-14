import AppendixJ.TwistAtFrame

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1400000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  [Z.IsPrime] (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z)

include gen cover

/-- A flag of the stated weights forces a curve. This proves the
dimension conclusion of J.2.6 directly in the weighted coordinate
ring, without any Chern classes or prescribed intersection numbers. -/
theorem SliceFrames.flag_curve {h p v : Fin 3 → K} (C : ScaleFlag F.atlas F.T.A h)
    (hp : F.T.A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : F.T.A *ᵥ v = 0)
    (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0) : A.dim = 1 := by
  obtain ⟨x⟩ := G.reading_nonempty cover
  have pos := (C.l x).isLt
  by_contra neq
  have large : 2 ≤ A.dim := by omega
  obtain ⟨π⟩ := finite_bracket_projection A gen cover
  obtain ⟨⟨i,ne⟩,q,hq⟩ := motionCofactor_survives C hp ep hv ev nv x
  obtain ⟨u,w⟩ := motionCofactor_kills p v
  obtain ⟨N,b,c⟩ := F.flag_cutoffs C hp ep hv ev cover
  have grid := flag_grid G u w hq N b c
  exact twist_no_grid (motionSpace (motionCofactor p v)) π large
    (motionSpace_finite _) (Submodule.subset_span (Set.mem_range_self i)) ne N grid

variable (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
    (fixed : FixedRanks Z B)
local notation "vrow" => verticalRow B G.φ.toRingHom G.p
local notation "srank" => Matrix.rank (spatialRows F.T.A vrow)
include Δ act fixed

theorem SliceFrames.moving_curve (two : srank = 2) : A.dim = 1 := by
  obtain ⟨_,p,v,hp,ep,hv,ev,nv,_⟩ := F.family_generators Δ act gen cover fixed (by omega)
  obtain ⟨_,⟨C⟩⟩ := F.one_motion_direction Δ act gen cover fixed two
  exact F.flag_curve gen cover C hp ep hv ev nv

theorem SliceFrames.large_not_two (large : 2 ≤ A.dim) : srank ≠ 2 := by
  intro two
  have := F.moving_curve gen cover Δ act fixed two
  omega

/-- This is exactly the pair of conclusions in the higher-dimensional
adapter. Its rank-two implication follows by excluding that rank. -/
theorem SliceFrames.higher_laws (large : 2 ≤ A.dim) :
    Nonempty (ScaleTrace F.atlas) ∧
      ∃ (S : Type) (_ring : CommRing S), srank = 2 → IntersectionInput S F.atlas F.T.A vrow :=
  ⟨F.scale_trace_all Δ act gen cover,ℤ,inferInstance,
    fun two => (F.large_not_two gen cover Δ act fixed large two).elim⟩

end Ericksen.AppendixJ
