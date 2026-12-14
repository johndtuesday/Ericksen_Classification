import CoframeQuotient
import AppendixJ.NormalizedField
import AppendixJ.TangentEquations
import AppendixJ.SliceGeometry

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial Matrix
variable {K : Type*} [Field K] [Algebra ℂ K] (φ : StateRing →ₐ[ℂ] K)
  {k : ℕ} {p : StateRing} {d : V} {Z : Ideal StateRing}

theorem state_weight_value (t : K) (h : IsWeightedHomogeneous Frame.weight p k) :
    orbitEval φ t p = t^k * φ p := by
  have e : aeval (R := ℂ) (fun n => φ (X n)) = φ := by ext; simp
  have a := natural_weight_evaluation (algebraMap ℂ K) Frame.weight h (fun n => φ (X n)) t
  change orbitEval φ t p = t^k * aeval (R := ℂ) (fun n => φ (X n)) p at a
  rwa [e] at a

/-- The weight lost by differentiating is restored by scaling the
tangent vector. The zero derivative also covers negative formal weights. -/
theorem state_weight_partial (t : K) (h : IsWeightedHomogeneous Frame.weight p k)
    (i : Fin 17) :
    orbitEval φ t (pderiv i p) * t ^ Frame.weight i = t^k * φ (pderiv i p) := by
  by_cases z : pderiv i p = 0
  · simp [z]
  have hi : IsWeightedHomogeneous (fun j => (Frame.weight j : ℤ)) p (k : ℤ) := by
    intro s hs
    rw [circuit_weight_int_cast,h hs]
  have hd := hi.pderiv (i := i) (sub_add_cancel (k : ℤ) (Frame.weight i : ℤ))
  obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr (show (pderiv i p).support ≠ ∅ from
    fun a => z (by simpa using a))
  have hw := hd (mem_support_iff.mp hs)
  rw [circuit_weight_int_cast] at hw
  have e : k - Frame.weight i + Frame.weight i = k := by omega
  rw [state_weight_value φ t (h.pderiv e),mul_right_comm,← pow_add,e]

variable (graded : ∀ f ∈ Z, ∀ n, weightedHomogeneousComponent Frame.weight n f ∈ Z)
include graded

theorem state_weight_hit (hit : Z ≤ RingHom.ker φ) (t : K) :
    Z ≤ RingHom.ker (orbitEval φ t) := by
  intro f hf
  apply RingHom.mem_ker.mpr
  have decomp := sum_weightedHomogeneousComponent Frame.weight f
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := Frame.weight) f)] at decomp
  rw [← decomp,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [state_weight_value φ t (weightedHomogeneousComponent_isWeightedHomogeneous k f),
    show φ _ = 0 from hit (graded f hf k),mul_zero]

theorem state_weight_tangent (C : ConeDifferential Z (circuitColumns d))
    (hit : Z ≤ RingHom.ker φ) (t : K) (v : Fin 17 → K) (tan : C.jac φ.toRingHom *ᵥ v = 0) :
    C.jac (orbitEval φ t).toRingHom *ᵥ (fun n => t ^ cylinderWeight n * v n) = 0 := by
  funext i
  let f := C.f i
  have hf : f ∈ Z := C.generates.le (Ideal.subset_span (Set.mem_range_self i))
  have decomp := sum_weightedHomogeneousComponent Frame.weight f
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := Frame.weight) f)] at decomp
  change (∑ n, orbitEval φ t (pderiv n f) * (t^Frame.weight n * v n)) = 0
  rw [← decomp]
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := Frame.weight) k f
  simp_rw [← mul_assoc,state_weight_partial φ t h,mul_assoc]
  rw [← Finset.mul_sum,tangent_all_equations C φ hit v tan (graded f hf k),mul_zero]

theorem state_weight_change (C : ConeDifferential Z (circuitColumns d))
    (hit : Z ≤ RingHom.ker φ) (t : K) (nt : t ≠ 0) :
    WeightedChange C φ.toRingHom (orbitEval φ t).toRingHom t := by
  refine ⟨nt,orbit_variable φ t,?_,?_,state_weight_tangent φ graded C hit t⟩
  · intro n
    change orbitEval φ t (eulerRows n) = t ^ cylinderWeight n * φ (eulerRows n)
    simp [eulerRows,orbitEval,show φ (MvPolynomial.C (cylinderWeight n : ℂ)) =
      algebraMap ℂ K (cylinderWeight n : ℂ) from φ.commutes _,mul_left_comm]
  · intro n j
    have h := complex_circuit_entry_grade d j n
    rw [complexCircuitDerivative,mkDerivation_X] at h
    exact state_weight_value φ t h

end Ericksen.AppendixJ.Integration
