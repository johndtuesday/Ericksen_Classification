import AppendixJ.FlagConstants
import AppendixJ.CurvePressure

namespace Ericksen.AppendixJ
open Matrix
variable {K X R : Type*} [Field K] [Algebra ℂ K] [CommRing R]
variable {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {h : Fin 3 → K}

/-- Remaining geometry on a one-dimensional family. The residue laws
are scalar. Only regularity of the original bracket coefficients is needed. -/
structure CurveRealization (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K)
    (h : Fin 3 → K) where
  D : CurveOrders K X
  places : ScalePlaces D S
  F : CurveFrame K
  scale : F.h = h
  differential : CurveDifferential S A F
  residues : ScalarResidues D differential.δ differential.f
  regular : ∀ x i j k, S.σ x * F.b i j k ∈ D.regular x

/-- Prepare all the geometric inputs to the transport proof and the
two alternative obstructions. The dimension statement is proved before
any complete-curve assumption is used. -/
theorem realize_curve (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (two : (spatialRows A h).rank = 2) (cover : FlagCover S A h)
    (inter : IntersectionInput R S A h) (G : CurveRealization S A h) :
    ∃ (L : CurveLines G.D) (p v : Fin 3 → K),
      L.scaleFrame = S.σ ∧ Nonempty (CurveResidues L G.F p v) ∧
      MovingCharts L G.F v ∧ RegularSpatial L G.F ∧
      VerticalTriple G.F p 1 ∧ VerticalTriple G.F v 0 := by
  obtain ⟨dim,⟨C⟩,p,v,hp,ep,hv,ev,nv⟩ := rank_two_flag T rk two cover inter
  rw [← G.scale] at C ep ev
  have top := scale_top_of_trace T
  obtain ⟨L,ls,lk,_⟩ := flag_curve_lines C G.places top hp ep hv ev nv
  obtain ⟨x,_⟩ := top 0 (fun y _ => (S.O y).zero_mem)
  refine ⟨L,p,v,ls,⟨horizontal_residues G.differential C G.places dim G.residues
    (x 0) hp ep hv ev nv L ls⟩,differential_charts G.differential C G.places L ls lk,?_,
    differential_vertical G.differential hp ep,differential_vertical G.differential hv ev⟩
  exact ⟨fun x i j k => by rw [ls]; exact G.regular x i j k⟩

theorem projected_pressure_bound [CharZero K] (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (two : (spatialRows A h).rank = 2) (cover : FlagCover S A h)
    (inter : IntersectionInput R S A h) (G : CurveRealization S A h)
    (triple : ∀ k, jacobiCycle G.F 0 1 2 k = 0) {ι : Type*} [Fintype ι]
    (B : Matrix ι (Fin 3) K) (cl : ∀ j, ClosedRow G.F (B j))
    (reg : ∀ j x i, S.σ x * B j i ∈ G.D.regular x) : B.rank ≤ 1 := by
  obtain ⟨L,p,v,ls,⟨U⟩,ch,sp,lp,lv⟩ := realize_curve T rk two cover inter G
  exact curve_pressure_rank B U ch sp (frame_jacobi_of_triple triple) lp lv cl
    (fun j x i => by rw [ls]; exact reg j x i)

structure MovingEquations (s u : ℂ) (G : CurveRealization S A h) : Prop where
  triple : ∀ k, jacobiCycle G.F 0 1 2 k = 0
  first : CurveSix G.F (curveKoszul G.F ![1,1,1])
  second : CurveSix G.F (curveKoszul G.F ![s,1,u])

variable [CharZero K]

theorem projected_motion_excluded (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (two : (spatialRows A h).rank = 2) (cover : FlagCover S A h)
    (inter : IntersectionInput R S A h) {s u : ℂ} (spec : SimpleRuler s 1 u)
    (geometry : m = 1 → ∃ G : CurveRealization S A h, MovingEquations s u G) : False := by
  obtain ⟨dim,_⟩ := rank_two_flag T rk two cover inter
  obtain ⟨G,eq⟩ := geometry dim
  obtain ⟨_,_,_,_,⟨U⟩,ch,sp,lp,lv⟩ := realize_curve T rk two cover inter G
  exact moving_curve_excluded U ch sp lp lv eq.triple spec.a spec.c (Ne.symm spec.bc)
    eq.first eq.second

end Ericksen.AppendixJ
