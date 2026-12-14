import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.MvPolynomial.CommRing

namespace Ericksen.AppendixJ
open MvPolynomial

variable {k : Type} [Field k] {s : ℕ}

/-- Fix the first j coordinates at the chosen point of affine s-space. -/
noncomputable def fixCoordinates (x : Fin s → k) (j : ℕ) :
    MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin s) k :=
  aeval (fun i => if i.val < j then C (x i) else X i)

/-- Fixing one more coordinate preserves all earlier specializations. -/
theorem fixCoordinates_comp (x : Fin s → k) (i j : ℕ) (h : i ≤ j) :
    (fixCoordinates x j).comp (fixCoordinates x i) = fixCoordinates x j := by
  ext t
  by_cases hi : t.val < i
  · simp [fixCoordinates,hi,lt_of_lt_of_le hi h]
  · simp [fixCoordinates,hi]

/-- The next coordinate displacement distinguishes consecutive prime kernels. -/
theorem coordinate_kernel_step (x : Fin s → k) (j : ℕ) (hj : j < s) :
    RingHom.ker (fixCoordinates x j).toRingHom <
      RingHom.ker (fixCoordinates x (j+1)).toRingHom := by
  apply lt_of_le_of_ne
  · intro f hf
    change fixCoordinates x j f = 0 at hf
    change fixCoordinates x (j+1) f = 0
    rw [← fixCoordinates_comp x j (j+1) (Nat.le_succ j),AlgHom.comp_apply,hf,map_zero]
  · intro eq
    let t : Fin s := ⟨j,hj⟩
    let f : MvPolynomial (Fin s) k := X t - C (x t)
    have hit : f ∈ RingHom.ker (fixCoordinates x (j+1)).toRingHom := by
      change fixCoordinates x (j+1) f = 0
      simp [fixCoordinates,f,t]
    rw [← eq] at hit
    change fixCoordinates x j f = 0 at hit
    have h : (X t : MvPolynomial (Fin s) k) = C (x t) := by
      simpa [fixCoordinates,f,t,sub_eq_zero] using hit
    have coeff := congrArg (MvPolynomial.coeff (Finsupp.single t 1)) h
    have nz : (0 : Fin s →₀ ℕ) ≠ Finsupp.single t 1 := by
      intro eq
      simpa using DFunLike.congr_fun eq t
    simp [nz] at coeff

/-- At the last step the kernel is precisely the ideal of the chosen point. -/
theorem coordinate_kernel_last (x : Fin s → k) :
    RingHom.ker (fixCoordinates x s).toRingHom = RingHom.ker (eval x) := by
  have full : (fixCoordinates x s).toRingHom = C.comp (eval x) := by
    apply ringHom_ext
    · intro z; simp [fixCoordinates]
    · intro i; simp [fixCoordinates,i.isLt]
  rw [full]
  ext f
  change C (eval x f) = (0 : MvPolynomial (Fin s) k) ↔ eval x f = 0
  simp

/-- Lift the flag ending at a prescribed point, keeping its chosen prime upstairs. -/
theorem lifted_coordinate_flag {A : Type} [CommRing A] [Algebra (MvPolynomial (Fin s) k) A]
    [Algebra.HasGoingDown (MvPolynomial (Fin s) k) A] (x : Fin s → k)
    (j : ℕ) (hj : j ≤ s) (Q : Ideal A) [Q.IsPrime]
    (over : Q.under (MvPolynomial (Fin s) k) = RingHom.ker (fixCoordinates x j).toRingHom) :
    (j : ℕ∞) ≤ Q.primeHeight := by
  induction j generalizing Q with
  | zero => simp
  | succ j ih =>
    let P := RingHom.ker (fixCoordinates x j).toRingHom
    haveI : P.IsPrime := RingHom.ker_isPrime _
    haveI : Q.LiesOver (Q.under (MvPolynomial (Fin s) k)) := ⟨rfl⟩
    have step : P < Q.under (MvPolynomial (Fin s) k) := by
      rw [over]
      exact coordinate_kernel_step x j hj
    obtain ⟨Q',lt,prime,lies⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := P) (q := Q.under (MvPolynomial (Fin s) k)) Q step
    have prev := ih (Nat.le_of_succ_le hj) Q' lies.over.symm
    exact (add_le_add_right prev 1).trans (Ideal.primeHeight_add_one_le_of_lt lt)

end Ericksen.AppendixJ
