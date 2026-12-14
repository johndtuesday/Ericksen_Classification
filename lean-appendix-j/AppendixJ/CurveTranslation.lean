import AppendixJ.CurveCenter

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] {d v : Fin 3 → K}

/-- A nonzero eigenvalue of a skew map makes its eigenvector null,
for a bilinear ruler over the function field. -/
theorem skew_eigen_null [CharZero K] {G : Matrix (Fin 3) (Fin 3) K} {r : K}
    (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G) (nr : r ≠ 0) (e : G *ᵥ v = r • v) :
    d 0*v 0^2+d 1*v 1^2+d 2*v 2^2 = 0 := by
  obtain ⟨g,rfl⟩ := skew_rotor hd hg
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 2
  simp [rotor,mulVec,dotProduct,Fin.sum_univ_three] at a b c
  apply (mul_eq_zero.mp (show r*(d 0*v 0^2+d 1*v 1^2+d 2*v 2^2) = 0 from ?_)).resolve_left nr
  linear_combination -(d 0*v 0*a+d 1*v 1*b+d 2*v 2*c)

variable [Algebra ℂ K] {D : CurveOrders K X}

/-- A regular local basis of the kernel line has a unit coordinate.
Here v is the global meromorphic generator and a its local coefficient. -/
def PrimitiveKernel (D : CurveOrders K X) (a : X → K) (v : Fin 3 → K) : Prop :=
  ∀ x, ∃ i, v i ≠ 0 ∧ v i / a x ∈ D.regular x ∧ (v i / a x)⁻¹ ∈ D.regular x

theorem order_square_ratio (x : X) {a b : K} {c : ℂ} (ha : a ≠ 0)
    (sq : a^2 = algebraMap ℂ K c * b^2) : b ≠ 0 ∧ D.ord x a = D.ord x b := by
  have nz := mul_ne_zero_iff.mp (sq ▸ pow_ne_zero 2 ha : algebraMap ℂ K c * b^2 ≠ 0)
  have nb : b ≠ 0 := fun z => nz.2 (by simp [z])
  have nc : c ≠ 0 := fun z => nz.1 (by simp [z])
  have t := congrArg (D.ord x) sq
  rw [D.product _ _ _ nz.1 nz.2,order_constant D x nc,pow_two,pow_two,
    D.product _ _ _ ha ha,D.product _ _ _ nb nb] at t
  exact ⟨nb,by omega⟩

/-- Two distinct diagonal ratios leave fixed squared coordinates
relative to v₀. This proof does not require adjoining square roots. -/
theorem joint_square_ratios {s u : ℂ} (hu : u ≠ 1)
    (fst : v 0^2 + v 1^2 + v 2^2 = 0)
    (snd : algebraMap ℂ K s*v 0^2 + v 1^2 + algebraMap ℂ K u*v 2^2 = 0)
    (i : Fin 3) : ∃ c : ℂ, v i^2 = algebraMap ℂ K c * v 0^2 := by
  have gap : algebraMap ℂ K u - 1 ≠ 0 := by
    simpa only [map_sub,map_one] using (complex_scalar_ne (K := K) (sub_ne_zero.mpr hu))
  fin_cases i
  · exact ⟨1,by simp⟩
  · refine ⟨(s-u)/(u-1),?_⟩
    simp only [map_div₀,map_sub,map_one]
    field_simp [gap]
    linear_combination algebraMap ℂ K u * fst - snd
  · refine ⟨(1-s)/(u-1),?_⟩
    change v 2^2 = algebraMap ℂ K ((1-s)/(u-1)) * v 0^2
    simp only [map_div₀,map_sub,map_one]
    field_simp [gap]
    linear_combination snd-fst

theorem fixed_kernel_impossible (C : CurveDegreeData D)
    (prim : PrimitiveKernel D C.kernelFrame v) (nv : v ≠ 0)
    (sq : ∀ i, ∃ c : ℂ, v i^2 = algebraMap ℂ K c * v 0^2) : False := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  obtain ⟨c,hc⟩ := sq i
  have n : v 0 ≠ 0 := by
    intro z
    exact pow_ne_zero 2 (show v i ≠ 0 from hi) (by rw [hc,z]; simp)
  apply (kernel_degree C).2.ne
  apply order_matches C.killing n
  intro x
  obtain ⟨j,nj,u,w⟩ := prim x
  obtain ⟨b,hb⟩ := sq j
  have o := (order_square_ratio (D := D) x nj hb).2
  have k := C.killing.nz x
  have e := D.product x _ _ (div_ne_zero nj k) k
  rw [div_mul_cancel₀ _ k,order_unit D x (div_ne_zero nj k) u w] at e
  omega

end Ericksen.AppendixJ
