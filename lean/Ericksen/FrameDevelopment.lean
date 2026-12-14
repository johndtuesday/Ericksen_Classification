import Ericksen.FrameFlatness
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility Matrix
open scoped ContDiff

def velocity (e : Fin 3 → V → V) (f : Fin 3 → V → ℝ) (i b : Fin 3) (z : V) :=
  along (e i) (f b) z

def gram (u : Fin 3 → Fin 3 → ℝ) (w : Vec 3) :=
  ∀ i j, ∑ a, u i a * u j a = if i = j then w i else 0

theorem dot_combination {u : Fin 3 → Fin 3 → ℝ} {w : Vec 3} (h : gram u w) (v : Vec 3) (k : Fin 3) :
    ∑ a, (∑ j, v j * u j a) * u k a = v k * w k := by
  calc
    _ = ∑ j, v j * ∑ a, u j a * u k a := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [show ∀ j, ∑ a, u j a * u k a = if j = k then w j else 0 from fun j => h j k]
      simp

theorem basis_tests {u : Fin 3 → Fin 3 → ℝ} {w : Vec 3} (h : gram u w) (hw : ∀ i, w i ≠ 0) :
    (∀ v : Vec 3, (∀ a, ∑ m, v m*u m a = 0) → v=0) ∧
    (∀ v : Vec 3, (∀ m, ∑ a, v a*u m a = 0) → v=0) := by
  let M : Mat := fun i a => u i a
  have orth : M*M.transpose = diagonal w := by
    ext i j
    simpa [mul_apply,diagonal_apply,M] using h i j
  have det : M.det ≠ 0 := by
    have eq := congrArg Matrix.det orth
    rw [det_mul,det_transpose,det_diagonal] at eq
    intro zero
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)) (by simpa [zero] using eq.symm)
  constructor
  · intro v hv
    apply eq_zero_of_mulVec_eq_zero (M := M.transpose) (by simpa using det)
    funext i
    simpa [Matrix.mulVec,dotProduct,M,mul_comm] using hv i
  · intro v hv
    apply eq_zero_of_mulVec_eq_zero (M := M) det
    funext i
    simpa [Matrix.mulVec,dotProduct,M,mul_comm] using hv i

lemma dot_derivative (f g : Fin 3 → V → ℝ) (u : V → V) (z : V)
    (hf : ∀ a, DifferentiableAt ℝ (f a) z) (hg : ∀ a, DifferentiableAt ℝ (g a) z) :
    along u (fun y => ∑ a, f a y*g a y) z =
      ∑ a, (along u (f a) z*g a z+f a z*along u (g a) z) := by
  have hd := HasFDerivAt.sum (u := Finset.univ) (fun a _ => (hf a).hasFDerivAt.mul (hg a).hasFDerivAt)
  simp only [along,hd.fderiv,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Koszul reconstruction in an actual Euclidean development. The metric
entries are measured on the patch. The connection equations are conclusions. -/
def of_development {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V) (x : V → Vec 9)
    (f : Fin 3 → V → ℝ) (w : Vec 3) (hw : ∀ i, w i ≠ 0)
    (he : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (e i) z)
    (hf : ∀ z ∈ U, ∀ b, ContDiffAt ℝ ∞ (f b) z)
    (hb : ∀ z ∈ U, ∀ i j, bracket (e i) (e j) z = ∑ m, coeff (x z) i j m • e m z)
    (metric : ∀ z ∈ U, gram (fun i a => velocity e f i a z) w) :
    Realization U e x w := by
  let u := velocity e f
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have du (z) (hz : z ∈ U) (i b) : ContDiffAt ℝ ∞ (u i b) z :=
    ((hf z hz b).fderiv_right (m := ∞) (by simp)).clm_apply (he z hz i)
  refine ⟨u,fun z hz i b => (du z hz i b).of_le le2,fun z hz => (basis_tests (metric z hz) hw).1,?_⟩
  intro z hz i j a
  let D := fun i j a => along (e i) (u j a) z
  let C := fun i j k => ∑ a, D i j a * u k a z
  have skew (i j k) : C i j k + C i k j = 0 := by
    have eq : (fun y => ∑ a, u j a y * u k a y) =ᶠ[𝓝 z] fun _ => if j=k then w j else 0 :=
      Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => metric y hy j k)
    have zero : along (e i) (fun y => ∑ a, u j a y*u k a y) z = 0 := by simp [along,eq.fderiv_eq]
    rw [dot_derivative (u j) (u k) (e i) z (fun a => (du z hz j a).differentiableAt (by simp))
      (fun a => (du z hz k a).differentiableAt (by simp)),Finset.sum_add_distrib] at zero
    simpa only [C,D,mul_comm] using zero
  have tors (i j k) : C i j k-C j i k = coeff (x z) i j k * w k := by
    have comm (a) : D i j a - D j i a = ∑ m, coeff (x z) i j m * u m a z :=
      frame_comm e (f a) z i j _ (hb z hz i j) ((hf z hz a).of_le le2)
        ((he z hz i).differentiableAt (by simp)) ((he z hz j).differentiableAt (by simp))
    calc
      _ = ∑ a, (D i j a - D j i a)*u k a z := by simp [C,sub_mul,Finset.sum_sub_distrib]
      _ = _ := by simp only [comm]; exact dot_combination (metric z hz) _ k
  have kos (i j k) : C i j k = gamma w (x z) i j k * w k := by
    unfold gamma
    simp only [smul_eq_mul]
    field_simp [hw k]
    linear_combination (w k) * (tors i j k - tors j k i + tors k i j +
      skew i j k + skew j i k - skew k i j)
  let residual := fun b => D i j b - ∑ m, gamma w (x z) i j m * u m b z
  have zero : residual = 0 := (basis_tests (metric z hz) hw).2 residual (fun k => by
    simp only [residual,sub_mul,Finset.sum_sub_distrib]
    rw [dot_combination (metric z hz) _ k]
    exact sub_eq_zero.mpr (kos i j k))
  exact sub_eq_zero.mp (congrFun zero a)

end
end Ericksen.Frame
