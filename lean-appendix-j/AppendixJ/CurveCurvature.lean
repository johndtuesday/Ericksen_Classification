import AppendixJ.CurveFrame

set_option maxHeartbeats 2800000
namespace Ericksen.AppendixJ
variable {K : Type*} [Field K] [Algebra ℂ K] (F : CurveFrame K)

/-- The full Jacobi row on the coefficient bundle, with the weight
one correction to derivatives of b. The two field brackets alone
would only give a relation modulo the kernel. -/
def FrameJacobi : Prop :=
  ∀ i j s k, F.D i (F.b j s k) + F.h i * F.b j s k -
    (F.D j (F.b i s k) + F.h j * F.b i s k) +
    (F.D s (F.b i j k) + F.h s * F.b i j k) +
    ∑ n, (F.b j s n * F.b i n k - F.b i s n * F.b j n k - F.b i j n * F.b n s k) = 0

def frameCurvature (i j : Fin 3) (z : Fin 3 → K) (k : Fin 3) : K :=
  frameDerivative F i (frameDerivative F j z) k + F.h i * frameDerivative F j z k -
  (frameDerivative F j (frameDerivative F i z) k + F.h j * frameDerivative F i z k) -
  ∑ n, F.b i j n * frameDerivative F n z k

/-- A weight-one row is closed if its alternating spatial derivatives
are its contraction against the coframe bracket. -/
def ClosedRow (f : Fin 3 → K) : Prop :=
  ∀ i j, F.D i (f j) + F.h i * f j - (F.D j (f i) + F.h j * f i) =
    ∑ n, F.b i j n * f n

variable {F} {μ v : Fin 3 → K}

/-- (C3) on an arbitrary coefficient triple. -/
theorem frame_curvature_formula (jac : FrameJacobi F) (i j : Fin 3) (z : Fin 3 → K) (k : Fin 3) :
    frameCurvature F i j z k = -∑ s, z s * (F.D s (F.b i j k) + F.h s * F.b i j k) := by
  have a := jac i j 0 k
  have b := jac i j 1 k
  have c := jac i j 2 k
  have h := F.horizontal i j (z k)
  simp only [frameCurvature,frameDerivative,Fin.sum_univ_three,map_add,
    Derivation.leibniz,smul_eq_mul] at a b c h ⊢
  linear_combination h + z 0*a + z 1*b + z 2*c

theorem frame_derivative_smul (F : CurveFrame K) (i) (a : K) (z : Fin 3 → K) (k) :
    frameDerivative F i (a • z) k = F.D i a * z k + a * frameDerivative F i z k := by
  simp only [frameDerivative,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,Fin.sum_univ_three]
  ring

theorem curvature_on_kernel (jac : FrameJacobi F) (kill : VerticalTriple F v 0)
    (i j k : Fin 3) : frameCurvature F i j v k = 0 := by
  rw [frame_curvature_formula jac]
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    kill.scale,kill.base,zero_mul,add_zero,neg_zero]

/-- Closedness is proved only along the kernel line. -/
theorem transport_closed (jac : FrameJacobi F) (kill : VerticalTriple F v 0)
    (nv : v ≠ 0) (trans : ∀ i, frameDerivative F i v = μ i • v) :
    ClosedRow F μ := by
  obtain ⟨k,nk⟩ := Function.ne_iff.mp nv
  intro i j
  have h := curvature_on_kernel jac kill i j k
  simp only [frameCurvature,trans,frame_derivative_smul,Pi.smul_apply,
    smul_eq_mul,Fin.sum_univ_three] at h
  apply mul_right_cancel₀ (show v k ≠ 0 from nk)
  rw [Fin.sum_univ_three]
  linear_combination h

end Ericksen.AppendixJ
