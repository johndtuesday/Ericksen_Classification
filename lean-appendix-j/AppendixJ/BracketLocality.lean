import AppendixJ.BracketPoints

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 270000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}

variable (G : GenericSlice K Z)

theorem GenericSlice.section_points (cover : CoversPuncture Z)
    {f : P} (wt : BracketSection f) (nz : G.φ f ≠ 0)
    (M : Ideal (G.sectionRing (G.φ f))) (hm : M.IsMaximal) :
    ∃ y : ProjectiveReading Z,
      ((G.φ (X y.q))⁻¹ * G.φ f ∈ G.ring y.q y.x ∧
        ((G.φ (X y.q))⁻¹ * G.φ f)⁻¹ ∈ G.ring y.q y.x) ∧
      ∀ a ∈ M, (a : K) ≠ 0 → (a : K)⁻¹ ∉ G.ring y.q y.x := by
  obtain ⟨x,hx,val,hM⟩ := G.section_point wt nz M hm
  have nx : x ≠ 0 := fun e => wt.origin (e ▸ val)
  obtain ⟨y,u,e⟩ := cover x hx nx
  obtain ⟨v,hv,ev⟩ := G.section_evaluation wt x val y u e
  have r : (G.φ (X y.q))⁻¹ * G.φ f ∈ G.ring y.q y.x := by
    rw [← wt G.φ]
    exact ((G.regular y.slice).ψ f).property
  refine ⟨y,⟨r,hv ▸ v.property⟩,?_⟩
  intro a ha na inv
  obtain ⟨g,hg⟩ := a.property
  have eq : (G.sectionMap (G.φ f)).rangeRestrict g = a := Subtype.ext hg
  obtain ⟨b,hb,eb⟩ := ev g
  have zero := eb.trans (hM g (eq.symm ▸ ha))
  let c : G.ring y.q y.x := ⟨(a : K)⁻¹,inv⟩
  have prod : b * c = 1 := Subtype.ext (show (b : K) * (a : K)⁻¹ = 1 by
    rw [hb,hg,mul_inv_cancel₀ na])
  have bad := congrArg (G.regular y.slice).ρ prod
  rw [map_mul,zero,zero_mul,map_one] at bad
  exact zero_ne_one bad

variable {G} {unit : G.globalUnits}

/-- The actual affine rings, with closed points detected by the
projective readings of the minimal family. -/
noncomputable def SliceFrames.scalar_charts (F : SliceFrames A (G.cover unit))
    (f : Fin (A.dim+1) → P) (wt : ∀ j, BracketSection (f j))
    (nz : ∀ j, G.φ (f j) ≠ 0) (cover : CoversPuncture Z) :
    ScalarCharts F.atlas (sectionOpen F.atlas (fun j => G.φ (f j))) where
  A j := G.sectionRing (G.φ (f j))
  regular j y hy := G.section_regular (G.φ (f j)) y hy.2
  points j := G.section_points cover (wt j) (nz j)
  fraction j y hy := G.section_fraction _ (nz j) y hy.1

noncomputable def SliceFrames.projectionCharts (F : SliceFrames A (G.cover unit))
    (f : Fin (A.dim+1) → P) (nz : ∀ j, G.φ (f j) ≠ 0)
    (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j) :
    ScaleCharts F.atlas :=
  (F.differentials Δ act).charts (fun j => G.φ (f j)) nz

noncomputable def SliceFrames.projectionLocality (F : SliceFrames A (G.cover unit))
    (f : Fin (A.dim+1) → P) (wt : ∀ j, BracketSection (f j))
    (nz : ∀ j, G.φ (f j) ≠ 0) (cover : CoversPuncture Z)
    (Δ : Fin A.dim → Derivation ℂ K K) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j) :
    ChartLocality (F.projectionCharts f nz Δ act) :=
  (F.differentials Δ act).locality nz (F.scalar_charts f wt nz cover)

end Ericksen.AppendixJ
