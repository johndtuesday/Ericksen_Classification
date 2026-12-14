import Ericksen.FrameRows
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility

theorem row_deriv {n : ℕ} (a : Row n) (v : V → Vec n) (x : V) (e : V → V)
    (h : ∀ j, DifferentiableAt ℝ (fun z => v z j) x) :
    DifferentiableAt ℝ (fun z => row a (v z)) x ∧
    along e (fun z => row a (v z)) x = row a (fun j => along e (fun z => v z j) x) := by
  induction a with
  | nil => exact ⟨differentiableAt_const _,by simp [along,row]⟩
  | cons head tail ih =>
    obtain ⟨j,w⟩ := head
    have hd := ((h j).hasFDerivAt.const_mul w).add ih.1.hasFDerivAt
    refine ⟨hd.differentiableAt,?_⟩
    change fderiv ℝ (fun z => w*v z j+row tail (v z)) x (e x) = _
    rw [hd.fderiv]
    simp only [row,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact congrArg (w * along e (fun z => v z j) x + ·) ih.2

theorem eval_row {n k : ℕ} (z : Vec k) (a : Row n) (v : Fin n → Poly k) :
    eval z (row a v) = row a (fun j => eval z (v j)) := by
  induction a with
  | nil => simp [row]
  | cons head tail ih =>
    obtain ⟨j,w⟩ := head
    simp [row, Algebra.smul_def, ih]

/-- Differential of a polynomial in n old slots in a specified n-vector of
polynomial directions, expressed on an extended state of size m. -/
def push {n m : ℕ} (embed : Fin n → Fin m) (P : Poly n) (v : Fin n → Poly m) : Poly m :=
  ∑ j, rename embed (pderiv j P) * v j

private theorem derivation_sum {n : ℕ} (a : Fin n → Poly n) :
    mkDerivation ℝ a = ∑ j, a j • pderiv j := by
  apply MvPolynomial.derivation_ext
  intro l
  rw [mkDerivation_X]
  have sum_eval (D : Fin n → Derivation ℝ (Poly n) (Poly n)) (u : Finset (Fin n)) :
      (∑ j ∈ u, D j) (X l) = ∑ j ∈ u, D j (X l) := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u h ih => simp [h,ih,Derivation.add_apply]
  rw [sum_eval]
  simp [Derivation.smul_apply,pderiv_X,Pi.single_apply]

/-- Evaluate an extended polynomial derivative at an actual state. Only the
old coordinates must be differentiable or have known directional derivatives. -/
theorem push_chain {n m : ℕ} (embed : Fin n → Fin m) (S : V → Vec n) (s : Vec m)
    (x : V) (e : V → V) (agr : s ∘ embed = S x)
    (hs : ∀ j, DifferentiableAt ℝ (fun z => S z j) x) (v : Fin n → Poly m)
    (dir : ∀ j, along e (fun z => S z j) x = eval s (v j)) (P : Poly n) :
    DifferentiableAt ℝ (readout S P) x ∧ along e (readout S P) x = eval s (push embed P v) := by
  let a : Fin n → Poly n := fun j => C (eval s (v j))
  have h := polynomial_chain S e a x hs (fun j => by simpa [readout,a] using dir j) P
  refine ⟨h.1,h.2.trans ?_⟩
  rw [derivation_sum]
  have he (u : Finset (Fin n)) :
      (∑ j ∈ u, a j • pderiv j) P = ∑ j ∈ u, a j * pderiv j P := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u h ih => simp [h,ih,Derivation.add_apply,Derivation.smul_apply]
  simp [he,readout,a,push,eval_rename,agr,mul_comm]

/-- Actual Cartesian frame brackets commute on a scalar up to the measured
bracket term. Second differentiability is needed for the scalar only. -/
theorem frame_comm (e : Fin 3 → V → V) (f : V → ℝ) (x : V) (i j : Fin 3) (b : Vec 3)
    (hb : bracket (e i) (e j) x = ∑ k, b k • e k x)
    (hf : ContDiffAt ℝ 2 f x) (hi : DifferentiableAt ℝ (e i) x) (hj : DifferentiableAt ℝ (e j) x) :
    along (e i) (along (e j) f) x - along (e j) (along (e i) f) x = ∑ k, b k * along (e k) f x := by
  rw [commutes_on_scalar _ _ _ _ hf hi hj, hb,map_sum]
  simp [along]

end
end Ericksen.Frame
