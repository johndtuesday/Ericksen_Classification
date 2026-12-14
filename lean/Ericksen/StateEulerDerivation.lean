import Ericksen.GradedComponentTangency
import Mathlib.RingTheory.Derivation.Lie

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- The Euler derivation of the actual state weighting on complex polynomials. -/
def complexStateEuler : Derivation ℂ StateRing StateRing :=
  ∑ j : Fin 17,Frame.weight j • ((X j : StateRing) • pderiv j)

private theorem sum_deriv_apply (S : Finset (Fin 17)) (d : Fin 17 → Derivation ℂ StateRing StateRing) (p : StateRing) :
    (∑ i∈S,d i) p=∑ i∈S,d i p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj,ih,Derivation.add_apply]

/-- On each homogeneous polynomial the Euler derivative multiplies by its weight. -/
theorem state_euler_on_grade {p : StateRing} {k : ℕ} (h : IsWeightedHomogeneous Frame.weight p k) :
    complexStateEuler p=k • p := by
  rw [complexStateEuler,sum_deriv_apply]
  simpa only [Derivation.smul_apply,smul_eq_mul] using h.sum_weight_X_mul_pderiv

/-- Euler sends each coordinate to its assigned weight times that coordinate. -/
theorem state_euler_coordinate (j : Fin 17) : complexStateEuler (X j)=Frame.weight j • (X j : StateRing) :=
  state_euler_on_grade (isWeightedHomogeneous_X ..)

/-- The complex determining column is homogeneous of its advertised natural degree. -/
theorem complex_circuit_entry_grade (d : V) (i : Fin 3) (j : Fin 17) :
    IsWeightedHomogeneous Frame.weight (complexCircuitDerivative d i (X j)) (Frame.weight j+1) := by
  intro s non
  simp only [complexCircuitDerivative,mkDerivation_X,coeff_map] at non
  have nz : MvPolynomial.coeff s (circuit d (geometricRhs d) i j)≠0 := fun eq => non (by rw [eq,map_zero])
  have h := determining_circuit_grade d i j nz
  change Finsupp.weight (fun k => (Frame.weight k:ℤ)) s= (Frame.weight j:ℤ)+1 at h
  rw [circuit_weight_int_cast] at h; exact_mod_cast h

/-- On the whole ambient polynomial ring, the Euler commutator with each
determining field equals that field. No equations are imposed in this identity. -/
theorem state_euler_determining_bracket (d : V) (i : Fin 3) :
    ⁅complexStateEuler,complexCircuitDerivative d i⁆=complexCircuitDerivative d i := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [Derivation.commutator_apply,state_euler_on_grade (complex_circuit_entry_grade d i j),
    state_euler_coordinate,map_nsmul,add_nsmul,one_nsmul,add_sub_cancel_left]

private theorem euler_stable_of_graded (I : Ideal StateRing)
    (h : ∀ p∈I,∀ k,weightedHomogeneousComponent Frame.weight k p∈I) {p : StateRing} (hp : p∈I) :
    complexStateEuler p∈I := by
  classical
  have eq := sum_weightedHomogeneousComponent Frame.weight p
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w:=Frame.weight) p)] at eq
  rw [←eq,map_sum]
  apply I.sum_mem
  intro k _
  rw [state_euler_on_grade (weightedHomogeneousComponent_isWeightedHomogeneous k p)]
  exact I.toAddSubmonoid.nsmul_mem (h p hp k) k

/-- Euler is tangent to the actual reduced state cone. -/
theorem paper_ideal_euler (d : V) {p : StateRing} (hp : p∈paperIdeal d) : complexStateEuler p∈paperIdeal d :=
  euler_stable_of_graded _ (fun _ h k => paper_ideal_homogeneous d h k) hp

/-- Euler is tangent to each irreducible component separately. -/
theorem paper_component_euler {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    {p : StateRing} (hp : p∈I) : complexStateEuler p∈I :=
  euler_stable_of_graded _ (fun _ mem k => paper_component_homogeneous h mem k) hp

end
end Ericksen.Plane
