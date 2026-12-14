import Ericksen.AmbientCompatibilityCone
import Mathlib.RingTheory.Polynomial.Nilpotent

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility
abbrev StateRing := MvPolynomial (Fin 17) ℂ

/-- Polynomial orbit through the generic point of a quotient. Its scalar
is an indeterminate, so all assertions include every homogeneous component. -/
def universalStateOrbit (I : Ideal StateRing) : StateRing →ₐ[ℂ] Polynomial (StateRing ⧸ I) :=
  aeval (scaleState Polynomial.X (fun i => Polynomial.C (Ideal.Quotient.mk I (X i))))

private theorem constant_residue (I : Ideal StateRing) (p : StateRing) :
    aeval (R:=ℂ) (fun i => Polynomial.C (Ideal.Quotient.mk I (X i))) p=
    Polynomial.C (Ideal.Quotient.mk I p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply,Ideal.Quotient.algebraMap_eq]; rfl
  | add p q h e => simp [h,e]
  | mul_X p i h => simp [h]

/-- Evaluation at scale one recovers the generic residue. -/
theorem state_orbit_at_one (I : Ideal StateRing) (p : StateRing) :
    (universalStateOrbit I p).eval 1=Ideal.Quotient.mk I p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [universalStateOrbit,Polynomial.algebraMap_apply,Ideal.Quotient.algebraMap_eq]; rfl
  | add p q h e => simp [h,e]
  | mul_X p i h => rw [map_mul,Polynomial.eval_mul,h,map_mul]; simp [universalStateOrbit,scaleState]

/-- A monomial contributes only at its state weight in the orbit polynomial. -/
theorem state_orbit_monomial (I : Ideal StateRing) (s : Fin 17 →₀ ℕ) (a : ℂ) :
    universalStateOrbit I (monomial s a)=
    Polynomial.monomial (Finsupp.weight Frame.weight s) (Ideal.Quotient.mk I (monomial s a)) := by
  let P : StateRing := monomial s a
  have grade : IsWeightedHomogeneous Frame.weight P (Finsupp.weight Frame.weight s) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h := natural_weight_evaluation (algebraMap ℂ (Polynomial (StateRing ⧸ I))) Frame.weight grade
    (fun i => Polynomial.C (Ideal.Quotient.mk I (X i))) Polynomial.X
  change universalStateOrbit I P=Polynomial.X^_ * aeval (R:=ℂ) _ P at h
  rw [constant_residue,mul_comm,Polynomial.C_mul_X_pow_eq_monomial] at h
  exact h

/-- Extracting a coefficient of the generic orbit gives the residue of
the corresponding ordinary weighted homogeneous component. -/
theorem state_orbit_coefficient (I : Ideal StateRing) (p : StateRing) (k : ℕ) :
    (universalStateOrbit I p).coeff k=Ideal.Quotient.mk I (weightedHomogeneousComponent Frame.weight k p) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [weightedHomogeneousComponent_apply,map_sum,map_sum,Polynomial.finset_sum_coeff,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [state_orbit_monomial,Polynomial.coeff_monomial]

/-- All actual compatibility relations vanish on the universal weighted
line modulo every radical ideal containing the paper ideal. -/
theorem paper_orbit_le_kernel {d : V} {I : Ideal StateRing} (rad : I.IsRadical) (le : paperIdeal d≤I) :
    paperIdeal d≤RingHom.ker (universalStateOrbit I).toRingHom := by
  letI : IsReduced (StateRing ⧸ I) := I.isRadical_iff_quotient_reduced.mp rad
  letI : IsReduced (Polynomial (StateRing ⧸ I)) :=
    ⟨fun p hp => Polynomial.ext (fun k => (Polynomial.isNilpotent_iff.mp hp k).eq_zero.trans (Polynomial.coeff_zero k).symm)⟩
  let x := fun i : Fin 17 => Polynomial.C (Ideal.Quotient.mk I (X i))
  apply paper_ideal_scale (algebraMap ℂ (Polynomial (StateRing ⧸ I))) d x Polynomial.X
  intro p hp
  change aeval (R:=ℂ) _ p=0
  rw [constant_residue,(Ideal.Quotient.eq_zero_iff_mem.mpr (le hp)),Polynomial.C_0]

/-- The raw prolonged ideal is homogeneous even before taking the radical. -/
theorem prolonged_ideal_homogeneous (d : V) {p : StateRing} (hp : p∈prolongedPaperIdeal d) (k : ℕ) :
    weightedHomogeneousComponent Frame.weight k p∈prolongedPaperIdeal d := by
  let I := prolongedPaperIdeal d
  have base : I≤RingHom.ker (universalStateOrbit I).toRingHom := by
    apply prolonged_ideal_scale
    intro q hq
    change aeval (R:=ℂ) _ q=0
    rw [constant_residue,Ideal.Quotient.eq_zero_iff_mem.mpr hq,Polynomial.C_0]
  have v : universalStateOrbit I p=0 := base hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [←state_orbit_coefficient I p k,v,Polynomial.coeff_zero])

/-- The actual radical is closed under extraction of every weighted component. -/
theorem paper_ideal_homogeneous (d : V) {p : StateRing} (hp : p∈paperIdeal d) (k : ℕ) :
    weightedHomogeneousComponent Frame.weight k p∈paperIdeal d := by
  have rad : (paperIdeal d).IsRadical := Ideal.radical_isRadical _
  have z : universalStateOrbit (paperIdeal d) p=0 := paper_orbit_le_kernel rad le_rfl hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [←state_orbit_coefficient _ p k,z,Polynomial.coeff_zero])

/-- Each irreducible component is preserved separately. Its minimal prime
is the entire kernel of the generic orbit polynomial. -/
theorem paper_component_orbit_kernel {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes) :
    RingHom.ker (universalStateOrbit I).toRingHom=I := by
  letI := h.1.1
  have lo := paper_orbit_le_kernel (d:=d) h.1.1.isRadical h.1.2
  have hi : RingHom.ker (universalStateOrbit I).toRingHom≤I := by
    intro p hp; apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [←state_orbit_at_one,show universalStateOrbit I p=0 from hp,Polynomial.eval_zero]
  exact le_antisymm hi (h.2 ⟨RingHom.ker_isPrime _,lo⟩ hi)

/-- A minimal prime of the paper ideal contains every homogeneous component
of each of its polynomials. No smooth or generic complex mark is required. -/
theorem paper_component_homogeneous {d : V} {I : Ideal StateRing} (h : I∈(paperIdeal d).minimalPrimes)
    {p : StateRing} (hp : p∈I) (k : ℕ) : weightedHomogeneousComponent Frame.weight k p∈I := by
  have z : universalStateOrbit I p=0 := by
    change p∈RingHom.ker (universalStateOrbit I).toRingHom; rwa [paper_component_orbit_kernel h]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [←state_orbit_coefficient _ p k,z,Polynomial.coeff_zero])

end
end Ericksen.Plane
