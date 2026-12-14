import Ericksen.LiftedBallAverage
import Ericksen.AxisExtension

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Euclidean length of a point in the product coordinates. -/
def fiveLength (p : Space) : ℝ := Real.sqrt ((radius p.1)^2 + p.2^2)

/-- Conditions on a measurable symmetric uniformly elliptic coefficient field.
Only the quadratic bounds and symmetry are required almost everywhere. -/
structure EllipticField (B : Space → Space →ₗ[ℝ] Space) (lo hi : ℝ) : Prop where
  measurable : ∀ v, AEStronglyMeasurable (fun p => B p v) volume
  bounds : ∀ᵐ p : Space, (∀ v w, pairing v (B p w) = pairing w (B p v)) ∧
    ∀ v, lo * pairing v v ≤ pairing v (B p v) ∧ pairing v (B p v) ≤ hi * pairing v v

/-- Global weak solution of a homogeneous divergence-form equation. -/
structure WeakSolution (B : Space → Space →ₗ[ℝ] Space) (u : Space → ℝ) (D : Space → Space) : Prop where
  phase_measurable : AEStronglyMeasurable u volume
  gradient_measurable : AEStronglyMeasurable D volume
  energy : ∀ K : Set Space, IsCompact K → IntegrableOn (fun p => u p ^ 2) K ∧
    IntegrableOn (fun p => pairing (D p) (D p)) K
  tests : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ v : Space, Integrable (fun p => u p * pairing v (cartesianGradient φ p)) ∧
      Integrable (fun p => φ p * pairing v (D p)) ∧
      (∫ p, u p * pairing v (cartesianGradient φ p)) = -(∫ p, φ p * pairing v (D p))) ∧
    Integrable (fun p => pairing (B p (D p)) (cartesianGradient φ p)) ∧
      (∫ p, pairing (B p (D p)) (cartesianGradient φ p)) = 0

/-- The remaining analytic estimate. K and α are uniform in coefficient field,
solution, constant a, points and scale. The pointwise conclusion is restricted
to continuity points of the supplied representative. -/
def interiorMeanHolder : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
    ∀ (B : Space → Space →ₗ[ℝ] Space) (u : Space → ℝ) (D : Space → Space),
    EllipticField B lo hi → WeakSolution B u D →
    ∀ (L a : ℝ), 0 < L → ∀ p ∈ fiveBall (L/2), ∀ q ∈ fiveBall (L/2),
      ContinuousAt u p → ContinuousAt u q →
      |u p - u q| ≤ K * (fiveLength (p-q)/L)^α *
        Real.sqrt ((∫ x in fiveBall L, (u x - a)^2) / volume.real (fiveBall L))

/-- The constitutive action used by the weak-extension theorem, as a linear map. -/
def liftedCoefficient (A : P → Fin 2 → Fin 2 → ℝ) (p : Space) : Space →ₗ[ℝ] Space where
  toFun := coefficientAction (A ![radius p.1,p.2]) (direction p.1)
  map_add' v w := by
    ext i <;> simp [coefficientAction,Fin.sum_univ_four] <;> ring
  map_smul' t v := by
    ext i <;> simp [coefficientAction,Fin.sum_univ_four] <;> ring

/-- Bounded quotient coefficients with the stated lower bound produce a
measurable five-dimensional field with ellipticity bounds lo and 2H. -/
theorem lifted_ellipticity {A : P → Fin 2 → Fin 2 → ℝ} {lo H : ℝ}
    (hH : 0 ≤ H) (ha : ∀ i j, ContinuousOn (fun y => A y i j) {y | 0 < y 0})
    (entries : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j) :
    EllipticField (liftedCoefficient A) lo (2*H) := by
  let U : Set Space := {p | 0 < radius p.1}
  let y := fun p : Space => (![radius p.1,p.2] : P)
  have cr : Continuous (fun p : Space => radius p.1) := by unfold radius; fun_prop
  have op : IsOpen U := isOpen_lt continuous_const cr
  have cy : Continuous y := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact cr
    · exact continuous_snd
  constructor
  · intro v
    have coef (i j : Fin 2) : ContinuousOn (fun p => A (y p) i j) U :=
      (ha i j).comp cy.continuousOn (fun _ hp => hp)
    have d (i : Fin 4) : ContinuousOn (fun p : Space => direction p.1 i) U :=
      (((continuous_apply i).comp continuous_fst).continuousOn).div cr.continuousOn (fun _ hp => ne_of_gt hp)
    have cv : ContinuousOn (fun p => liftedCoefficient A p v) U := by
      apply ContinuousOn.prodMk
      · apply continuousOn_pi.mpr
        intro i
        exact ((coef 0 0).mul continuousOn_const).add (((coef 0 1).mul continuousOn_const).mul (d i))
      · exact ((coef 1 0).mul (continuousOn_finset_sum _ (fun i _ => (d i).mul continuousOn_const))).add
          ((coef 1 1).mul continuousOn_const)
    have m := cv.aestronglyMeasurable (μ := volume) op.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ p : Space, p ∈ U from ae_positive_radius)] at m
  · filter_upwards [ae_positive_radius] with p hp
    have unit := direction_unit p.1 hp
    exact ⟨coefficient_symmetric _ (entries (y p) hp 1 0).1 _,
      fun v => ⟨coefficient_coercive _ lo (lower _ hp) _ unit v,
        coefficient_upper _ hH (fun i j => (entries (y p) hp i j).2) _ unit v⟩⟩

/-- The unrestricted weak data for the interior estimate follow from the
classical quotient PDE and the phase gradient bound. -/
theorem lifted_weak_solution {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H) (grad : halfPlaneGradientBound ψ C)
    (eqn : ∀ y : P, 0 < y 0 → (∑ i : Fin 2, fderiv ℝ
      (fun q : P => (q 0)^3 * quotientFlux A ψ i q) y (basisVector i)) = 0) :
    WeakSolution (liftedCoefficient A) (scalarLift ψ) (cartesianGradient (scalarLift ψ)) := by
  have w := weak_axis_extension A ψ H C hH hC ha hψ bound grad eqn
  exact ⟨scalar_aestronglyMeasurable hψ.continuousOn,gradient_aestronglyMeasurable hψ,w.1,w.2⟩

end
end Ericksen.Plane.RadialLift
