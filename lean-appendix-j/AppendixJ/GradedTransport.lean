import AppendixJ.SliceLaws
import AppendixJ.TangentEquations
import AppendixJ.NormalizedField

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1650000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (φ : P →ₐ[ℂ] K) (t : K)

theorem GradedCone.orbit_closed (graded : GradedCone Z) (hit : Z ≤ RingHom.ker φ) :
    Z ≤ RingHom.ker (orbitEval φ t) := by
  intro p hp
  apply RingHom.mem_ker.mpr
  have eq := sum_weightedHomogeneousComponent cylinderWeight p
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) p)] at eq
  rw [← eq,map_sum]
  exact Finset.sum_eq_zero fun k _ => (orbit_weight φ t
    (weightedHomogeneousComponent_isWeightedHomogeneous k p)).trans <|
    by rw [show φ _ = 0 from hit (graded p hp k),mul_zero]

/-- Compute the scaled partial on each monomial. When the exponent
vanishes the derivative is zero, even at a vanishing reading. -/
theorem orbit_partial {p : P} {k : ℕ} (wt : IsWeightedHomogeneous cylinderWeight p k)
    (i : Fin 17) :
    orbitEval φ t (pderiv i p) * t ^ cylinderWeight i = t ^ k * φ (pderiv i p) := by
  rw [p.as_sum,map_sum,map_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  let d := s - Finsupp.single i 1
  have e : Finsupp.weight cylinderWeight d + cylinderWeight i = k := by
    have a : d + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel h
    have eq := congrArg (Finsupp.weight cylinderWeight) a
    rw [map_add,Finsupp.weight_single,one_smul,wt (mem_support_iff.mp hs)] at eq
    exact eq
  rw [orbit_weight φ t (isWeightedHomogeneous_monomial cylinderWeight d _ rfl),
    mul_right_comm,← pow_add,e]

theorem GradedCone.rescale_tangent (graded : GradedCone Z) (hit : Z ≤ RingHom.ker φ)
    (A : ConeDifferential Z B) (v : Fin 17 → K) (tan : A.jac φ.toRingHom *ᵥ v = 0) :
    A.jac (orbitEval φ t).toRingHom *ᵥ (fun n => t ^ cylinderWeight n * v n) = 0 := by
  funext i
  have hp : A.f i ∈ Z := A.generates.le (Ideal.subset_span (Set.mem_range_self i))
  have eq := sum_weightedHomogeneousComponent cylinderWeight (A.f i)
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) (A.f i))] at eq
  change (∑ n, orbitEval φ t (pderiv n (A.f i)) * (t^cylinderWeight n * v n)) = 0
  rw [← eq]
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := cylinderWeight) k (A.f i)
  simp_rw [← mul_assoc,orbit_partial φ t h,mul_assoc]
  rw [← Finset.mul_sum,tangent_all_equations A φ hit v tan (graded _ hp k),mul_zero]

def ColumnWeights (B : Matrix (Fin 17) (Fin 3) P) : Prop :=
  ∀ n i, IsWeightedHomogeneous cylinderWeight (B n i) (cylinderWeight n+1)

theorem GradedCone.change_of_frame (graded : GradedCone Z) (hit : Z ≤ RingHom.ker φ)
    (A : ConeDifferential Z B) (wt : ColumnWeights B) (nt : t ≠ 0) :
    WeightedChange A φ.toRingHom (orbitEval φ t).toRingHom t := by
  refine ⟨nt,orbit_variable φ t,?_,fun n i => orbit_weight φ t (wt n i),
    graded.rescale_tangent φ t hit A⟩
  intro n
  change orbitEval φ t (eulerRows n) = t ^ cylinderWeight n * φ (eulerRows n)
  simp [eulerRows,orbitEval,show φ (MvPolynomial.C (cylinderWeight n : ℂ)) =
    algebraMap ℂ K (cylinderWeight n : ℂ) from φ.commutes _,mul_left_comm]

end Ericksen.AppendixJ
