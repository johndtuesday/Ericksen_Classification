import AppendixJ.ConeLaws

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Algebraic data on a component supporting the spatial derivations.
The entries of B are the unscaled spatial columns on the 17 readings. -/
structure ComponentFields (I : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) where
  D : Fin 3 → Derivation ℂ (P ⧸ I) (P ⧸ I)
  E : Derivation ℂ (P ⧸ I) (P ⧸ I)
  columns : fieldMatrix (Ideal.Quotient.mkₐ ℂ I) D = B.map (Ideal.Quotient.mkₐ ℂ I)
  euler : ∀ i, E (Ideal.Quotient.mkₐ ℂ I (X i)) = Ideal.Quotient.mkₐ ℂ I (eulerRows i)
  hom : ∀ j, ⁅E,D j⁆ = D j
  br : ∀ i j f, ⁅D i,D j⁆ f = ∑ n, Ideal.Quotient.mkₐ ℂ I (bracketRow X i j n) * D n f

/-- The hypotheses on a selected graded prime, separated from the
coframe and the field action on the surrounding component. -/
structure PolynomialFamily (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) where
  equations : ConeDifferential Z B
  graded : GradedCone Z
  weights : ColumnWeights B
  fixed : FixedRanks Z B
  brackets : BracketCover Z

variable {I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {s u : ℂ} (spec : SimpleRuler s 1 u) (sub : I ≤ Z)
  (M : ComponentFields I B) (fixed : FixedRanks Z B)
  (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))

include spec sub M fixed co

/-- The moving branch is excluded already on the chosen family.
Neither the size of the ambient component nor a center test is needed. -/
theorem FamilyGeometry.not_moving {K Y : Type} [Field K] [Algebra ℂ K]
    (H : FamilyGeometry K Y ℤ Z B) : (spatialRows H.A H.h).rank ≠ 2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro two
  obtain ⟨rank,cover⟩ := scale_ranks_of_fibers H.chart fixed H.fiber
  apply projected_motion_excluded H.trace rank two (cover two) (H.intersection two) spec
  intro dim
  obtain ⟨C⟩ := H.curve two dim
  let χ := Ideal.Quotient.liftₐ I H.φ (fun _ hp => H.chart.hit (sub hp))
  have act : ChartAction (Ideal.Quotient.mkₐ ℂ I) χ M.D M.E B H.φ :=
    ⟨Ideal.Quotient.mk_surjective,fun _ => rfl,M.columns,M.euler,M.hom,M.br⟩
  obtain ⟨G,read⟩ := curve_of_chart_action dim C act
  exact ⟨G,closed_coframe_transfer G read H.chart.hit H.chart.nonvertex co⟩

omit fixed in
theorem PolynomialFamily.positive_stationary [Z.IsPrime] (L : PolynomialFamily Z B)
    {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (pos : 0 < (B.map (eval x)).rank) :
    (B.map (eval x)).rank = 1 ∧ jetEuler x ∈ LinearMap.range (B.map (eval x)).mulVecLin := by
  obtain ⟨K,⟨H⟩⟩ := L.graded.family_geometry L.equations L.weights L.fixed L.brackets hx nx
  obtain ⟨rank,_⟩ := scale_ranks_of_fibers H.chart L.fixed H.fiber
  have cmp := rank_comparison_of_immersion H.chart (L.fixed x hx nx)
  obtain ⟨le,lift⟩ := scale_at_state H.trace rank cmp pos
  have ne := H.not_moving spec sub M L.fixed co
  rw [← cmp.spatial] at ne
  exact ⟨by omega,lift⟩

end Ericksen.AppendixJ
