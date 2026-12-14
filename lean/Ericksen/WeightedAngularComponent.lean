import Ericksen.ComplexAngularPolynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

namespace Ericksen.Plane
noncomputable section
open MvPolynomial
open scoped Polynomial

/-- Follow the weighted orbit of the generic augmented point modulo I,
using an indeterminate for the scale. -/
def weightedOrbit (I : Ideal AugmentedRing) :
    AugmentedRing →ₐ[ℂ] Polynomial (AugmentedRing ⧸ I) :=
  aeval (fun i=>Polynomial.X^(augmentedWeight i)*Polynomial.C (Ideal.Quotient.mk I (X i)))

/-- The defining equations of the pre-level locus hold along the universal
weighted orbit. This is an ideal-level hypothesis on the augmented equations. -/
def orbitStable (J : Ideal AugmentedRing) : Prop := J ≤ RingHom.ker (weightedOrbit J).toRingHom

/-- At scale one the orbit recovers the original residue class. -/
theorem weighted_orbit_one (I : Ideal AugmentedRing) (p : AugmentedRing) :
    (weightedOrbit I p).eval 1=Ideal.Quotient.mk I p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [weightedOrbit,Polynomial.algebraMap_apply,Ideal.Quotient.algebraMap_eq]; rfl
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Polynomial.eval_mul,hp]; congr 1
                    simp [weightedOrbit]

/-- Passing to a larger ideal commutes with the universal orbit substitution. -/
theorem weighted_orbit_factor {J I : Ideal AugmentedRing} (le : J≤I) (p : AugmentedRing) :
    (weightedOrbit J p).map (Ideal.Quotient.factor le)=weightedOrbit I p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [weightedOrbit,Polynomial.algebraMap_apply,Ideal.Quotient.algebraMap_eq]; rfl
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Polynomial.map_mul,hp]; congr 1
                    simp [weightedOrbit]

/-- Every irreducible component of the closed weighted locus is stable.
The polynomial orbit kernel is prime and lies between J and its minimal prime. -/
theorem minimal_prime_orbit_kernel {J I : Ideal AugmentedRing} (stable : orbitStable J)
    (component : I∈J.minimalPrimes) : RingHom.ker (weightedOrbit I).toRingHom=I := by
  letI := component.1.1
  have low : J≤RingHom.ker (weightedOrbit I).toRingHom := by
    intro p hp
    change weightedOrbit I p=0
    rw [←weighted_orbit_factor component.1.2,show weightedOrbit J p=0 from stable hp,Polynomial.map_zero]
  have high : RingHom.ker (weightedOrbit I).toRingHom≤I := by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [←weighted_orbit_one,show weightedOrbit I p=0 from hp,Polynomial.eval_zero]
  exact le_antisymm high (component.2 ⟨RingHom.ker_isPrime _,low⟩ high)

/-- A nonzero angular level cannot contain any component. Its value on
the universal orbit at scale zero would otherwise be the nonzero constant G. -/
theorem angular_level_avoids_component {J I : Ideal AugmentedRing} (stable : orbitStable J)
    (component : I∈J.minimalPrimes) (G : ℂ) (nz : G≠0) : angularPolynomial-C G∉I := by
  letI := component.1.1
  intro h
  rw [←minimal_prime_orbit_kernel stable component] at h
  change weightedOrbit I (angularPolynomial-C G)=0 at h
  rw [map_sub,sub_eq_zero] at h
  have w : weightedOrbit I angularPolynomial=Polynomial.X^2*
      angularExpression (fun i=>Polynomial.C (Ideal.Quotient.mk I (X i))) := by
    rw [weightedOrbit,angular_polynomial_aeval,angular_expression_weight]
  rw [w] at h
  have e:=congrArg (Polynomial.eval (0 : AugmentedRing ⧸ I)) h
  have eq : (0:AugmentedRing ⧸ I)=algebraMap ℂ (AugmentedRing ⧸ I) G := by
    simpa [weightedOrbit,Polynomial.algebraMap_apply] using e
  exact nz ((algebraMap ℂ (AugmentedRing ⧸ I)).injective (by simpa using eq.symm))

end
end Ericksen.Plane
