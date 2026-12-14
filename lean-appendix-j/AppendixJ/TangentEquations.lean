import AppendixJ.ConeDifferential

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P}

/-- The kernel of the chosen Jacobian tests the differential of every
equation of the family, even when the point has extra relations. -/
theorem tangent_all_equations (C : ConeDifferential Z B) (φ : P →ₐ[ℂ] K)
    (hit : Z ≤ RingHom.ker φ) (v : Fin 17 → K) (tan : C.jac φ.toRingHom *ᵥ v = 0)
    {p : P} (hp : p ∈ Z) : (∑ i, φ (pderiv i p) * v i) = 0 := by
  let q := Ideal.Quotient.mkₐ ℂ Z
  let e := Ideal.Quotient.liftₐ Z φ (fun _ h => hit h)
  have gen : Ideal.span (Set.range C.f) = RingHom.ker q := C.generates.trans (by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem.symm)
  obtain ⟨u,h⟩ := relation_differentials q C.f gen (p := p) (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  have row (i) : φ (pderiv i p) = ∑ j, e (u j) * φ (pderiv i (C.f j)) := by
    have a := congrArg e (h i)
    rw [map_sum] at a
    simp only [map_mul] at a
    exact a
  simp only [row,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  have a : ∑ i, φ (pderiv i (C.f j)) * v i = 0 := congrFun tan j
  rw [a,mul_zero]

end Ericksen.AppendixJ
