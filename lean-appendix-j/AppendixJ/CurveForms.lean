import AppendixJ.CurveCurvature
import AppendixJ.CurveDegree

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
variable {K : Type*} [Field K] [Algebra ℂ K]
variable {F : CurveFrame K} {v p z μ f : Fin 3 → K} {a : K}

/-- Contracting the kernel equation against a vertical lift. This
uses the weight-zero components of v, so the vertical action is zero. -/
theorem contract_transport (trans : ∀ i, frameDerivative F i v = μ i • v)
    (lift : VerticalTriple F z a) (k : Fin 3) :
    ∑ i, z i * (∑ j, v j * F.b i j k) = (z ⬝ᵥ μ) * v k := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => congrArg (fun w : Fin 3 → K => z i * w k) (trans i))
  simp only [frameDerivative,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    lift.base,zero_add] at h
  rw [h,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem transport_horizontal (ker : KernelBasis F v)
    (trans : ∀ i, frameDerivative F i v = μ i • v) : v ⬝ᵥ μ = 0 := by
  obtain ⟨k,nk⟩ := Function.ne_iff.mp ker.1
  have h := contract_transport trans ker.2.1 k
  have alt : (∑ i, v i * ∑ j, v j * F.b i j k) = -(∑ i, v i * ∑ j, v j * F.b i j k) := by
    simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [F.skew j i k]
    ring
  rw [h] at alt
  apply (mul_eq_zero.mp (show v ⬝ᵥ μ * v k = 0 from ?_)).resolve_right nk
  have two : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (complex_scalar_ne (K := K) (a := 2) (by norm_num))
  apply mul_left_cancel₀ two
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp alt

/-- A closed weight-one row on a vertical triple has a derivative
given by the corrected coefficient triple. -/
theorem closed_row_vertical (cl : ClosedRow F f) (lift : VerticalTriple F z a) (i : Fin 3) :
    F.D i (z ⬝ᵥ f) = verticalCorrection F i z a ⬝ᵥ f := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => congrArg (fun b => z j*b) (cl i j))
  have b := lift.base (f i)
  have e := lift.scale
  simp only [dotProduct,verticalCorrection,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,frameDerivative,add_mul,sub_mul,Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Pi.single_apply,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Fin.sum_univ_three,map_add,Derivation.leibniz,smul_eq_mul] at h b e ⊢
  linear_combination h + b + f i * e

theorem vertical_value_constant (ker : KernelBasis F v) (lift : VerticalTriple F p 1)
    (cl : ClosedRow F f) (ann : v ⬝ᵥ f = 0) (i : Fin 3) : F.D i (p ⬝ᵥ f) = 0 := by
  obtain ⟨t,e⟩ := ker.2.2 _ (corrected_vertical lift (fun j => by simp) i)
  rw [closed_row_vertical cl lift,e,smul_dotProduct,ann,smul_zero]

theorem transport_rate_constant (jac : FrameJacobi F) (ker : KernelBasis F v)
    (lift : VerticalTriple F p 1) (trans : ∀ i, frameDerivative F i v = μ i • v)
    (i : Fin 3) : F.D i (p ⬝ᵥ μ) = 0 :=
  vertical_value_constant ker lift (transport_closed jac ker.2.1 ker.1 trans)
    (transport_horizontal ker trans) i

theorem pressure_on_kernel (cl : ClosedRow F f) (kill : VerticalTriple F v 0)
    (trans : ∀ i, frameDerivative F i v = μ i • v) (i : Fin 3) :
    F.D i (v ⬝ᵥ f) + F.h i * (v ⬝ᵥ f) = μ i * (v ⬝ᵥ f) := by
  rw [closed_row_vertical cl kill,verticalCorrection,trans,zero_smul,add_zero,
    sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,sub_add_cancel]

/-- The connection changes by a logarithmic derivative when the
local generator is replaced by a nonzero rational multiple. -/
theorem transport_gauge (trans : ∀ i, frameDerivative F i v = μ i • v)
    (u : K) (nu : u ≠ 0) (i : Fin 3) :
    frameDerivative F i (u • v) = (μ i + F.D i u / u) • (u • v) := by
  funext k
  rw [frame_derivative_smul,trans]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem rate_gauge_independent (lift : VerticalTriple F p 1) (μ : Fin 3 → K) (u : K) :
    p ⬝ᵥ (fun i => μ i + F.D i u / u) = p ⬝ᵥ μ := by
  simp only [dotProduct,mul_add,← mul_div_assoc,Finset.sum_add_distrib,
    ← Finset.sum_div,lift.base,zero_div,add_zero]

end Ericksen.AppendixJ
