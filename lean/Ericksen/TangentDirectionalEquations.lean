import Ericksen.RealCoordinateNormalization

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MvPolynomial

/-- Formal derivative in the constant ambient direction v, evaluated at x. -/
def directionValue (x v : AugmentedIndex → ℝ) (p : MvPolynomial AugmentedIndex ℝ) : ℝ :=
  eval x (mkDerivation ℝ (fun i=>C (v i)) p)

/-- The formal constant-direction derivation agrees with the actual real
Cartesian derivative of polynomial evaluation. -/
theorem direction_value_fderiv (x v : AugmentedIndex → ℝ) (p : MvPolynomial AugmentedIndex ℝ) :
    directionValue x v p=fderiv ℝ (fun y=>eval y p) x v := by
  let γ:=fun t : ℝ=>x+t • v
  have base : γ 0=x := by simp [γ]
  have vel : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have formal:=trajectory_polynomial_derivative (fun i=>C (v i)) γ 0
    (by rw [show polynomialVelocity (fun i=>C (v i)) (γ 0)=v by funext i; simp [polynomialVelocity]]; exact vel) p
  have actual:=((state_polynomial_smooth p).differentiable (by norm_num) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 vel
  simpa [directionValue,base] using formal.unique actual

/-- An equation vanishing only on the principal open patch h ≠ 0 still
annihilates the tangent of the original real set at points of that patch. -/
theorem tangent_patch_equation (K : Set (AugmentedIndex → ℝ)) (h q : MvPolynomial AugmentedIndex ℝ)
    (x v : AugmentedIndex → ℝ) (hx : x∈K) (nonzero : eval x h≠0)
    (vanish : ∀ y∈K,eval y h≠0 → eval y q=0) (tv : v∈realAlgebraicTangent K x) :
    directionValue x v q=0 := by
  have mem : h*q∈vanishingIdeal K := by
    intro y hy; rw [map_mul]; by_cases z : eval y h=0
    · simp [z]
    · simp [vanish y hy z]
  have dh : directionValue x v (h*q)=0 := by
    rw [direction_value_fderiv]
    exact (Submodule.mem_iInf _).mp tv ⟨_,mem⟩
  simpa [directionValue,Derivation.leibniz,smul_eq_mul,vanish x hx nonzero,nonzero] using dh

/-- Substitute the normalization polynomials for coefficient variables and
the specified ambient coordinate for the last, univariate variable. -/
def fiberEquation {s : ℕ} (φ : Fin s → MvPolynomial AugmentedIndex ℝ) (j : AugmentedIndex) :
    Polynomial (MvPolynomial (Fin s) ℝ) →+* MvPolynomial AugmentedIndex ℝ :=
  Polynomial.eval₂RingHom (bind₁ φ).toRingHom (X j)

/-- Killing all normalization differentials kills the derivative of
every polynomial in the normalization readings. -/
theorem normalization_coefficient_derivative {s : ℕ} (φ : Fin s → MvPolynomial AugmentedIndex ℝ)
    (x v : AugmentedIndex → ℝ) (kill : ∀ i,directionValue x v (φ i)=0)
    (p : MvPolynomial (Fin s) ℝ) : directionValue x v (bind₁ φ p)=0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [directionValue]
  | add p q hp hq => simpa only [directionValue,map_add] using (show directionValue x v (bind₁ φ p)+directionValue x v (bind₁ φ q)=0 by rw [hp,hq,add_zero])
  | mul_X p i hp =>
    simp only [map_mul,bind₁_X_right,directionValue,Derivation.leibniz,smul_eq_mul,map_add] at *
    simp [hp,kill]

/-- In a direction killing the normalization readings, only the explicit
coordinate contributes to the derivative of a fiber equation. -/
theorem fiber_direction_derivative {s : ℕ} (φ : Fin s → MvPolynomial AugmentedIndex ℝ)
    (j : AugmentedIndex) (x v : AugmentedIndex → ℝ) (kill : ∀ i,directionValue x v (φ i)=0)
    (p : Polynomial (MvPolynomial (Fin s) ℝ)) :
    directionValue x v (fiberEquation φ j p)=eval x (fiberEquation φ j p.derivative)*v j := by
  let F:=fiberEquation φ j
  have c (a : MvPolynomial (Fin s) ℝ) : F (Polynomial.C a)=bind₁ φ a := Polynomial.eval₂_C ..
  have var : F Polynomial.X=X j := Polynomial.eval₂_X ..
  have add (a b : MvPolynomial AugmentedIndex ℝ) :
      directionValue x v (a+b)=directionValue x v a+directionValue x v b := by simp [directionValue]
  have mul (a b : MvPolynomial AugmentedIndex ℝ) :
      directionValue x v (a*b)=eval x a*directionValue x v b+eval x b*directionValue x v a := by
    simp [directionValue,Derivation.leibniz,smul_eq_mul]
  change directionValue x v (F p)=eval x (F p.derivative)*v j
  induction p using Polynomial.induction_on with
  | C a => simp [c,normalization_coefficient_derivative φ x v kill]
  | add p q hp hq => simp only [map_add,add,hp,hq]; ring
  | monomial n a ih =>
    rw [pow_succ Polynomial.X n,←mul_assoc]
    generalize Polynomial.C a*Polynomial.X^n=u at ih ⊢
    rw [Polynomial.derivative_mul]
    simp only [map_add,map_mul,var,mul,Polynomial.derivative_X,map_one,mul_one,ih]
    have dj : directionValue x v (X j)=v j := by simp [directionValue]
    rw [dj]; ring

end
end Ericksen.Plane
