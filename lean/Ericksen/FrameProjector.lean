import Ericksen.FrameDevelopment
import Ericksen.ConstantSpectrum

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility Matrix Cartesian
open scoped ContDiff

/-- With squared column lengths w, this is the actual Euclidean rank-one projector. -/
def tensor (e : Fin 3 → V → V) (w : Vec 3) (i : Fin 3) (z : V) : Mat :=
  fun a b => e i z a * e i z b / w i

private lemma div_tensor (e : Fin 3 → V → V) (w : Vec 3) (i : Fin 3) (z : V)
    (de : DifferentiableAt ℝ (e i) z) (a : Fin 3) :
    divergence (tensor e w i) z a =
    (along (e i) (fun y => e i y a) z + e i z a * Matrix.trace (jac (e i) z)) / w i := by
  have dp (b : Fin 3) := (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).hasFDerivAt.comp z de.hasFDerivAt
  have val (b : Fin 3) : fderiv ℝ (fun y => tensor e w i y a b) z (basisVector b) =
      (e i z a*jac (e i) z b b+e i z b*jac (e i) z a b)/(w i) := by
    have hd := ((dp a).mul (dp b)).mul_const (w i)⁻¹
    change fderiv ℝ (fun y => (e i y a * e i y b) / w i) z (basisVector b) = _
    rw [show fderiv ℝ (fun y => (e i y a * e i y b) / w i) z = _ from by simpa only [div_eq_mul_inv] using hd.fderiv]
    simp [jac,div_eq_mul_inv]
    ring
  have act : along (e i) (fun y => e i y a) z = (jac (e i) z).mulVec (e i z) a := by
    change fderiv ℝ ((ContinuousLinearMap.proj a : V →L[ℝ] ℝ) ∘ e i) z _ = _
    rw [(dp a).fderiv,mat_action]
    rfl
  simp only [divergence,val,act,Matrix.trace,Matrix.diag,Matrix.mulVec,dotProduct,
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

/-- Divergence of e_i is the contracted connection in any moving basis,
including a basis with unequal constant lengths. -/
private lemma divergence_trace (e : Fin 3 → V → V) (z : V) (w : Vec 3) (hw : ∀ i, w i ≠ 0)
    (g : gram (fun i a => e i z a) w) (G : Mat) (i : Fin 3)
    (de : DifferentiableAt ℝ (e i) z)
    (h : ∀ j a, along (e j) (fun y => e i y a) z = ∑ m, G m j * e m z a) :
    Matrix.trace (jac (e i) z) = Matrix.trace G := by
  let M : Mat := fun a i => e i z a
  have unit : IsUnit M := mulVec_injective_iff_isUnit.mp (by
    have ker := (basis_tests g hw).1
    intro v u eq
    apply sub_eq_zero.mp
    apply ker
    intro a
    have heq : M.mulVec (v-u) = 0 := by rw [Matrix.mulVec_sub,eq,sub_self]
    simpa [M,Matrix.mulVec,dotProduct,mul_comm] using congrFun heq a)
  have fact : jac (e i) z * M = M * G := by
    ext a j
    change (jac (e i) z).mulVec (e j z) a = ∑ m, M a m * G m j
    rw [mat_action]
    have eq := congrArg (fun L : V →L[ℝ] ℝ => L (e j z))
      (((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.comp z de.hasFDerivAt).fderiv)
    exact (eq.symm.trans (h j a)).trans (by simp [M,mul_comm])
  have inv := (Matrix.isUnit_iff_isUnit_det M).mp unit
  calc
    _ = Matrix.trace (jac (e i) z * M * M⁻¹) := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ inv,mul_one]
    _ = Matrix.trace (M * G * M⁻¹) := by rw [fact]
    _ = _ := by rw [Matrix.trace_mul_cycle,Matrix.nonsing_inv_mul _ inv,one_mul]

private theorem force_weights (w : Vec 3) (hw : ∀ i, w i ≠ 0) (x : Vec 9) (a : Fin 2) (j : Fin 3) :
    gamma w x a.castSucc a.castSucc j * w j / w a.castSucc +
      (if a.castSucc=j then ∑ k, gamma w x k a.castSucc k else 0) = force x a j := by
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  fin_cases a <;> fin_cases j <;>
    simp [gamma,coeff,force,Fin.sum_univ_three] <;>
    simp only [show idx (0:Fin 3) (0:Fin 3) = 0 from rfl,
      show idx (0:Fin 3) (1:Fin 3) = 1 from rfl,
      show idx (0:Fin 3) (2:Fin 3) = 2 from rfl,
      show idx (1:Fin 3) (0:Fin 3) = 3 from rfl,
      show idx (1:Fin 3) (1:Fin 3) = 4 from rfl,
      show idx (1:Fin 3) (2:Fin 3) = 5 from rfl,
      show idx (2:Fin 3) (0:Fin 3) = 6 from rfl,
      show idx (2:Fin 3) (1:Fin 3) = 7 from rfl,
      show idx (2:Fin 3) (2:Fin 3) = 8 from rfl] <;>
    field_simp [h0,h1,h2] <;> ring

/-- Measured work of the actual Cartesian projector, in the three moving
directions. This also identifies the work in the two constant diagonal rulers. -/
theorem projector_work (e : Fin 3 → V → V) (w : Vec 3) (hw : ∀ i, w i ≠ 0)
    (x : Vec 9) (z : V) (g : gram (fun i a => e i z a) w) (de : ∀ i, DifferentiableAt ℝ (e i) z)
    (conn : ∀ j i a, along (e j) (fun y => e i y a) z = ∑ m, gamma w x j i m * e m z a)
    (a : Fin 2) (j : Fin 3) :
    dot (divergence (tensor e w a.castSucc) z) (e j z) = force x a j := by
  let i := a.castSucc
  have trace := divergence_trace e z w hw g (fun m k => gamma w x k i m) i (de i) (fun j b => conn j i b)
  have dk : ∑ b, along (e i) (fun y => e i y b) z * e j z b = gamma w x i i j * w j := by
    simp only [conn]
    exact dot_combination g _ j
  have gg := g i j
  change (∑ b, divergence (tensor e w i) z b * e j z b) = _
  simp only [div_tensor _ _ i z (de i),trace,div_mul_eq_mul_div,add_mul,← Finset.sum_div,
    Finset.sum_add_distrib,dk]
  rw [show ∑ b, e i z b * Matrix.trace (fun m k => gamma w x k i m) * e j z b =
      (∑ b, e i z b * e j z b) * Matrix.trace (fun m k => gamma w x k i m) by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; ring,gg,add_div]
  rw [← force_weights w hw x a j]
  change _ = gamma w x i i j*w j/w i+(if i=j then ∑ k, gamma w x k i k else 0)
  by_cases h : i=j
  · simp [h,Matrix.trace,Matrix.diag,hw]
  · simp [h]

end
end Ericksen.Frame
