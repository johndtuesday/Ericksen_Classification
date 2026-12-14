import AppendixJ.ScaleFibers
import AppendixJ.ScaleCurveData

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y R : Type*} [Field K] [CharZero K] [Algebra ℂ K] [CommRing R]
variable {m : ℕ} {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

/-- The remaining geometry of the family. Supply local realizations
of the polynomial columns, a top trace, and only the dimension-appropriate
intersection or scalar curve data. No ranks or commutators are stipulated. -/
structure FamilyGeometry (K Y R : Type*) [Field K] [Algebra ℂ K] [CommRing R]
    (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) where
  dim : ℕ
  S : ScaleAtlas K Y dim
  A : Matrix (Fin dim) (Fin 3) K
  h : Fin 3 → K
  φ : P →ₐ[ℂ] K
  chart : ChartImmersion Z B φ.toRingHom A h
  fiber : ∀ y, ScaleFiber S A h Z B y
  trace : ScaleTrace S
  intersection : (spatialRows A h).rank = 2 → IntersectionInput R S A h
  curve : (spatialRows A h).rank = 2 → dim = 1 → Nonempty (ScaleCurveData S chart)

/-- Reduce incidence to the geometry of the selected family, the
center tests, and the component equations. All three sets of local
pivots and the entire moving frame are constructed in this proof. -/
theorem family_meets_cylinder {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal P) [I.IsPrime] (sub : I ≤ Z)
    (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (tests : CenterPivot I s u)
    (D : Fin 3 → Derivation ℂ (P ⧸ I) (P ⧸ I)) (E : Derivation ℂ (P ⧸ I) (P ⧸ I))
    (columns : fieldMatrix (Ideal.Quotient.mkₐ ℂ I) D = B.map (Ideal.Quotient.mkₐ ℂ I))
    (euler : ∀ i, E (Ideal.Quotient.mkₐ ℂ I (X i)) = Ideal.Quotient.mkₐ ℂ I (eulerRows i))
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, ⁅D i,D j⁆ f = ∑ n, Ideal.Quotient.mkₐ ℂ I (bracketRow X i j n) * D n f)
    (co : ∀ y ∈ zeroLocus Z, y ≠ 0 → SpatialCoframe s u y (B.map (eval y)))
    (fixed : FixedRanks Z B) (G : FamilyGeometry K Y R Z B) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ cylinderState r a b ∈ zeroLocus Z ∧
      cylinderState r a b ∈ zeroLocus I := by
  obtain ⟨rk,cover⟩ := scale_ranks_of_fibers G.chart fixed G.fiber
  apply component_meets_cylinder spec I Z sub stable large tests D E B columns euler
    hom br co fixed G.φ G.chart G.trace rk cover G.intersection
  intro two one
  obtain ⟨C⟩ := G.curve two one
  let χ := Ideal.Quotient.liftₐ I G.φ (fun _ hp => G.chart.hit (sub hp))
  have act : ChartAction (Ideal.Quotient.mkₐ ℂ I) χ D E B G.φ :=
    ⟨Ideal.Quotient.mk_surjective,fun _ => rfl,columns,euler,hom,br⟩
  exact curve_of_chart_action one C act

end Ericksen.AppendixJ
