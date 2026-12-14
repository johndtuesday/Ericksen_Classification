import Ericksen.AngularDimensionCut
import Mathlib.RingTheory.Nullstellensatz

namespace Ericksen.Plane
noncomputable section
open MvPolynomial Set

/-- The weighted orbit before taking any quotient. Its coefficients are
polynomials in the original augmented coordinates. -/
def freeWeightedOrbit : AugmentedRing →ₐ[ℂ] Polynomial AugmentedRing :=
  aeval (fun i=>Polynomial.X^(augmentedWeight i)*Polynomial.C (X i))

theorem free_orbit_quotient (I : Ideal AugmentedRing) (p : AugmentedRing) :
    (freeWeightedOrbit p).map (Ideal.Quotient.mk I)=weightedOrbit I p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [freeWeightedOrbit,weightedOrbit,Polynomial.algebraMap_apply,Ideal.Quotient.algebraMap_eq]; rfl
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Polynomial.map_mul,hp]; congr 1
                    simp [freeWeightedOrbit,weightedOrbit]

theorem free_orbit_evaluation (p : AugmentedRing) (x : AugmentedIndex → ℂ) (t : ℂ) :
    ((freeWeightedOrbit p).map (eval x)).eval t=eval (fun i=>t^(augmentedWeight i)*x i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [freeWeightedOrbit,Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Polynomial.map_mul,Polynomial.eval_mul,hp]; congr 1
                    simp [freeWeightedOrbit]; exact mul_comm _ _

/-- Invariance of a point set under nonzero complex scales implies the
ideal-level orbit identity for its Zariski closure. Scale zero may leave the
input set. The proof uses infinitely many nonzero scales. -/
theorem orbit_stable_of_point_scaling (V : Set (AugmentedIndex → ℂ))
    (stable : ∀ x∈V,∀ t : ℂ,t≠0 → (fun i=>t^(augmentedWeight i)*x i)∈V) :
    orbitStable (vanishingIdeal V) := by
  intro p hp
  change weightedOrbit (vanishingIdeal V) p=0
  rw [←free_orbit_quotient]
  ext n
  rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem]
  intro x hx
  have zero : (freeWeightedOrbit p).map (eval x)=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff (Set.finite_singleton (0:ℂ))).mono
    intro t ht
    change ((freeWeightedOrbit p).map (eval x)).eval t=0
    rw [free_orbit_evaluation]
    exact hp _ (stable x hx t ht.2)
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using congrArg (fun q : Polynomial ℂ=>q.coeff n) zero

/-- The complex Zariski closure of any subset at nonzero physical angular
level has dimension at most two if its scaling-invariant pre-level set has
dimension at most three. No irreducibility or closedness is assumed of
either point set. Dimensions are Krull dimensions of coordinate rings. -/
theorem augmented_subset_dimension_two (V W : Set (AugmentedIndex → ℂ)) (sub : W⊆V)
    (stable : ∀ x∈V,∀ t : ℂ,t≠0 → (fun i=>t^(augmentedWeight i)*x i)∈V)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal V)≤3)
    (G : ℂ) (nz : G≠0) (level : ∀ x∈W,angularExpression x=G) :
    ringKrullDim (AugmentedRing ⧸ vanishingIdeal W)≤2 := by
  let J:=vanishingIdeal V
  have inc : J ⊔ Ideal.span {angularPolynomial-C G} ≤ vanishingIdeal W := by
    apply sup_le (fun _ hp x hx=>hp x (sub hx))
    apply ((vanishingIdeal W).span_singleton_le_iff_mem).mpr
    intro x hx
    change eval x (angularPolynomial-C G)=0
    rw [map_sub,eval_C,sub_eq_zero]
    exact (angular_polynomial_aeval x).trans (level x hx)
  exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor inc) (Ideal.Quotient.factor_surjective inc)).trans
    (angular_level_dimension_two J (orbit_stable_of_point_scaling V stable) G nz bound)

end
end Ericksen.Plane
