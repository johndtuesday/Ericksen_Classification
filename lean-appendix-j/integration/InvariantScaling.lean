import InvariantConeFamily
import AppendixJ.WeightSeparation

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

/-- Euler tangency forces the ideal to contain every weighted homogeneous
part of each of its polynomials. In the quotient these parts are
eigenvectors of the descended Euler operator with different weights. -/
theorem euler_stable_graded (T : Ideal StateRing)
    (stable : ∀ p ∈ T, complexStateEuler p ∈ T) {p : StateRing} (hp : p ∈ T) (k : ℕ) :
    weightedHomogeneousComponent Frame.weight k p ∈ T := by
  classical
  let g := fun i => weightedHomogeneousComponent Frame.weight i p
  let v := fun i => Ideal.Quotient.mk T (g i)
  let s := (weightedHomogeneousComponent_finsupp (w := Frame.weight) p).toFinset
  by_cases hk : k ∈ s
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    let E := descendStateDerivation T complexStateEuler stable
    apply separate_weight_sum E.toLinearMap v _ s _ hk
    · intro i
      change Ideal.Quotient.mk T (complexStateEuler (g i)) = _
      rw [state_euler_on_grade (weightedHomogeneousComponent_isWeightedHomogeneous i p),map_nsmul]
      change i • v i = (i : ℂ) • v i
      rw [Nat.cast_smul_eq_nsmul]
    · have decomp := sum_weightedHomogeneousComponent Frame.weight p
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := Frame.weight) p)] at decomp
      simpa [v,g,s,← map_sum,decomp] using Ideal.Quotient.eq_zero_iff_mem.mpr hp
  · have zero : g k = 0 := by simpa [s,g,Function.mem_support] using hk
    change g k ∈ T
    rw [zero]
    exact T.zero_mem

/-- Each minimal family selected for the rank test is a weighted cone.
All nonzero complex scales preserve its closed points. -/
theorem minimal_family_scale_closed {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) {P : Ideal (StateRing ⧸ I)}
    (family : PuncturedMinimal (liftedField component) (bracketClass I) P)
    (u : ℂˣ) (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I))) :
    scale Frame.weight u x ∈ zeroLocus (P.comap (Ideal.Quotient.mk I)) := by
  classical
  let T := P.comap (Ideal.Quotient.mk I)
  have stable (p : StateRing) (hp : p ∈ T) : complexStateEuler p ∈ T :=
    family.stable none (Ideal.Quotient.mk I p) hp
  intro p hp
  have decomp := sum_weightedHomogeneousComponent Frame.weight p
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := Frame.weight) p)] at decomp
  rw [← decomp,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change eval₂ (RingHom.id ℂ) (fun i => (u : ℂ)^Frame.weight i * x i) _ = 0
  rw [natural_weight_evaluation (RingHom.id ℂ) Frame.weight
    (weightedHomogeneousComponent_isWeightedHomogeneous k p)]
  have van := hx _ (euler_stable_graded T stable hp k)
  change eval₂ (RingHom.id ℂ) x _ = 0 at van
  rw [van,mul_zero]

end Ericksen.AppendixJ.Integration
