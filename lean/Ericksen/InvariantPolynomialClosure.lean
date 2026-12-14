import Ericksen.AxialRankDrop
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.Polynomial.Basic

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- A polynomial vector field on the normalized real coordinates. -/
def polynomialVelocity (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (x : AugmentedIndex → ℝ) (i : AugmentedIndex) := eval x (A i)

/-- The derivative of any polynomial along an integral curve is its
formal directional derivative evaluated on that curve. -/
theorem trajectory_polynomial_derivative (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (γ : ℝ → AugmentedIndex → ℝ) (t : ℝ) (vel : HasDerivAt γ (polynomialVelocity A (γ t)) t)
    (p : MvPolynomial AugmentedIndex ℝ) :
    HasDerivAt (fun s=>eval (γ s) p) (eval (γ t) (mkDerivation ℝ A p)) t := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (hasDerivAt_const t r)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have vi : HasDerivAt (fun s=>γ s i) (eval (γ t) (A i)) t := hasDerivAt_pi.mp vel i
    simpa [Derivation.leibniz,smul_eq_mul,add_comm,mul_comm] using hp.mul vi

/-- Local integral curves in a set make its real vanishing ideal stable
under the polynomial derivation. The set need not be a manifold. -/
theorem invariant_vanishing_derivation (K : Set (AugmentedIndex → ℝ))
    (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (curves : ∀ x∈K,∃ γ : ℝ → AugmentedIndex → ℝ,γ 0=x ∧ (∀ᶠ t in 𝓝 0,γ t∈K) ∧
      HasDerivAt γ (polynomialVelocity A x) 0)
    {p : MvPolynomial AugmentedIndex ℝ} (hp : p∈vanishingIdeal K) :
    mkDerivation ℝ A p∈vanishingIdeal K := by
  intro x hx
  obtain ⟨γ,base,inside,vel⟩:=curves x hx
  rw [←base] at vel ⊢
  have dp:=trajectory_polynomial_derivative A γ 0 vel p
  have zero : HasDerivAt (fun t=>eval (γ t) p) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (inside.mono fun t ht=>hp _ ht)
  exact dp.unique zero

/-- A stable polynomial ideal has a finite generating list whose
directional derivatives are polynomial linear combinations of that same list. -/
theorem finite_generator_system (J : Ideal (MvPolynomial AugmentedIndex ℝ))
    (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (stable : ∀ p∈J,mkDerivation ℝ A p∈J) :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial AugmentedIndex ℝ)
      (c : Fin n → Fin n → MvPolynomial AugmentedIndex ℝ),
      Ideal.span (range g)=J ∧ ∀ i,∑ j,c i j*g j=mkDerivation ℝ A (g i) := by
  classical
  obtain ⟨n,g,gen⟩:=Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp inferInstance J)
  change Ideal.span (range g)=J at gen
  have mem (i) : mkDerivation ℝ A (g i)∈Ideal.span (range g) := by
    rw [gen]; apply stable; rw [←gen]; exact Ideal.subset_span ⟨i,rfl⟩
  choose c hc using fun i=>Ideal.mem_span_range_iff_exists_fun.mp (mem i)
  exact ⟨n,g,c,gen,hc⟩

/-- A continuous matrix of coefficients on a compact time interval
propagates zero data in a finite homogeneous linear system. -/
theorem zero_linear_system {n : ℕ} (v : ℝ → Fin n → ℝ) (c : ℝ → Fin n → Fin n → ℝ)
    (a b : ℝ) (ab : a≤b) (cont : ∀ i j,ContinuousOn (fun t=>c t i j) (Icc a b))
    (vel : ∀ t∈Icc a b,HasDerivAt v (fun i=>∑ j,c t i j*v t j) t) (initial : v a=0) : v b=0 := by
  let B:=fun t=>∑ i,∑ j,‖c t i j‖
  have reg : ContinuousOn B (Icc a b) :=
    continuousOn_finset_sum _ fun i _=>continuousOn_finset_sum _ fun j _=>(cont i j).norm
  obtain ⟨s,_,big⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) reg
  have nonneg (t) : 0≤B t := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _
  have est (t) (ht : t∈Ico a b) : ‖fun i=>∑ j,c t i j*v t j‖≤B s*‖v t‖+0 := by
    rw [add_zero]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (nonneg s) (norm_nonneg _))).mpr
    intro i
    calc ‖∑ j,c t i j*v t j‖ ≤ ∑ j,‖c t i j*v t j‖ := norm_sum_le _ _
         _ ≤ ∑ j,‖c t i j‖*‖v t‖ := by
           apply Finset.sum_le_sum; intro j _; rw [norm_mul]
           exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
         _ = (∑ j,‖c t i j‖)*‖v t‖ := (Finset.sum_mul ..).symm
         _ ≤ B s*‖v t‖ := by
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           exact (Finset.single_le_sum (fun j _=>Finset.sum_nonneg fun k _=>norm_nonneg (c t j k))
             (Finset.mem_univ i)).trans (big ⟨ht.1,ht.2.le⟩)
  have h:=norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=B s) (ε:=0)
    (fun t ht=>(vel t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(vel t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (by rw [initial,norm_zero]) est b ⟨ab,le_rfl⟩
  exact norm_le_zero_iff.mp (by simpa [gronwallBound] using h)

/-- A polynomial trajectory starting on the zero set of a stable ideal
stays there across every closed interval on which it is defined. -/
theorem stable_zero_locus_trajectory (J : Ideal (MvPolynomial AugmentedIndex ℝ))
    (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ) (stable : ∀ p∈J,mkDerivation ℝ A p∈J)
    (γ : ℝ → AugmentedIndex → ℝ) (a b : ℝ) (ab : a≤b)
    (vel : ∀ t∈Icc a b,HasDerivAt γ (polynomialVelocity A (γ t)) t)
    (initial : γ a∈zeroLocus J) : γ b∈zeroLocus J := by
  obtain ⟨n,g,c,gen,system⟩:=finite_generator_system J A stable
  let v:=fun t i=>eval (γ t) (g i)
  let C:=fun t i j=>eval (γ t) (c i j)
  have cont : ContinuousOn γ (Icc a b) := fun t ht=>(vel t ht).continuousAt.continuousWithinAt
  have ode (t) (ht : t∈Icc a b) : HasDerivAt v (fun i=>∑ j,C t i j*v t j) t := by
    apply hasDerivAt_pi.mpr; intro i
    have dp:=trajectory_polynomial_derivative A γ t (vel t ht) (g i)
    simpa [←system i,C,v] using dp
  have atA : v a=0 := by
    funext i; apply initial; rw [←gen]; exact Ideal.subset_span ⟨i,rfl⟩
  have atB:=zero_linear_system v C a b ab
    (fun i j=>(c i j).continuous_eval.comp_continuousOn cont) ode atA
  intro p hp
  rw [←gen] at hp
  obtain ⟨k,rfl⟩:=Ideal.mem_span_range_iff_exists_fun.mp hp
  have zero (i) : eval (γ b) (g i)=0 := congrFun atB i
  simp [zero]

/-- Polynomial trajectories starting in the real algebraic closure of
a locally invariant set stay in that closure on their interval of existence. -/
theorem invariant_algebraic_closure (K : Set (AugmentedIndex → ℝ))
    (A : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (curves : ∀ x∈K,∃ γ : ℝ → AugmentedIndex → ℝ,γ 0=x ∧ (∀ᶠ t in 𝓝 0,γ t∈K) ∧
      HasDerivAt γ (polynomialVelocity A x) 0)
    (γ : ℝ → AugmentedIndex → ℝ) (a b : ℝ) (ab : a≤b)
    (vel : ∀ t∈Icc a b,HasDerivAt γ (polynomialVelocity A (γ t)) t)
    (initial : γ a∈zeroLocus (vanishingIdeal K)) : γ b∈zeroLocus (vanishingIdeal K) :=
  stable_zero_locus_trajectory _ A (fun _ hp=>invariant_vanishing_derivation K A curves hp) γ a b ab vel initial

end
end Ericksen.Plane
