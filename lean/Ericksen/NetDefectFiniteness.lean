import Ericksen.NetConeDilation
import Ericksen.WeightedVertexSection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Evaluating the coefficient of a weighted scale orbit extracts the homogeneous
part of the same weight at the original point. -/
theorem net_orbit_coefficient (x : Fin 9 → ℂ) (p : MvPolynomial (Fin 9) ℂ) (k : ℕ) :
    (eval₂Hom Polynomial.C (fun j => Polynomial.X^netStateWeight j*Polynomial.C (x j)) p).coeff k =
      eval x (weightedHomogeneousComponent netStateWeight k p) := by
  classical
  have const (q : MvPolynomial (Fin 9) ℂ) :
      eval₂Hom Polynomial.C (fun j => Polynomial.C (x j)) q=Polynomial.C (eval x q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,eval₂Hom_X',eval_X,hp]
  conv_lhs => rw [p.as_sum]
  rw [weightedHomogeneousComponent_apply,map_sum,map_sum,Polynomial.finset_sum_coeff,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  let q := monomial s (coeff s p)
  have grade : IsWeightedHomogeneous netStateWeight q (Finsupp.weight netStateWeight s) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have eq := natural_weight_evaluation Polynomial.C netStateWeight grade (fun j => Polynomial.C (x j)) Polynomial.X
  change eval₂Hom Polynomial.C _ q=Polynomial.X^_ * eval₂Hom Polynomial.C _ q at eq
  rw [const,mul_comm,Polynomial.C_mul_X_pow_eq_monomial] at eq
  rw [eq,Polynomial.coeff_monomial]

/-- Every homogeneous component of a polynomial vanishing on the physical
patch cone vanishes on that cone, including on its singular locus. -/
theorem net_patch_homogeneous {U : Set V} {S : V → Vec 9} {p : MvPolynomial (Fin 9) ℂ}
    (hp : p ∈ vanishingIdeal (netPatchCone U S)) (k : ℕ) :
    weightedHomogeneousComponent netStateWeight k p ∈ vanishingIdeal (netPatchCone U S) := by
  intro x hx
  let q := eval₂Hom Polynomial.C (fun j => Polynomial.X^netStateWeight j*Polynomial.C (x j)) p
  have eq : q=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t _
    exact (net_scale_ray x p t).trans (hp _ (net_patch_cone_dilation hx t))
  rw [←net_orbit_coefficient]
  exact congrArg (fun z : Polynomial ℂ => z.coeff k) eq |>.trans (Polynomial.coeff_zero _)

/-- The three linear measurements X, Y, and Z in (p,r,q,u,s,v,a,b,c) slot order. -/
def netDefectMeasures : Fin 3 → MvPolynomial (Fin 9) ℂ := ![X 3+X 5,X 1+X 4,X 0+X 2]

/-- All three defect measurements have weight one for the actual six-plus-three grading. -/
theorem net_defect_measure_grade (i : Fin 3) : IsWeightedHomogeneous netStateWeight (netDefectMeasures i) 1 := by
  fin_cases i <;> apply IsWeightedHomogeneous.add <;> apply isWeightedHomogeneous_X

/-- Any nonempty or empty patch cone whose three defects isolate the origin
has coordinate ring finite over its three defect readings. Reducibility is allowed. -/
theorem net_defect_finite {U : Set V} {S : V → Vec 9}
    (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0) :
    let I := vanishingIdeal (netPatchCone U S)
    FiniteMeasurements (K:=ℂ) (fun i => Ideal.Quotient.mk I (netDefectMeasures i)) := by
  intro I
  apply weighted_vertex_finite netStateWeight I (fun _ h => net_patch_homogeneous h) netDefectMeasures
    (fun _ => 1) (fun _ => Nat.zero_lt_one) net_defect_measure_grade
  intro x hx h
  have inside : x ∈ netPatchCone U S := by
    change x ∈ zeroLocus (vanishingIdeal (netScaledImage U S))
    exact fun p hp => hx _ (fun _ hq => hq _ hp)
  apply onlyZero x inside
  · simpa [netDefectMeasures] using h 0
  · simpa [netDefectMeasures] using h 1
  · simpa [netDefectMeasures] using h 2
end
end Ericksen.OneTwist
