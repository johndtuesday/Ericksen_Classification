import Ericksen.TangentDirectionalEquations

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial

/-- Choose polynomial representatives for the normalization coordinates.
Every original coordinate then satisfies a monic equation over those
readings on the whole real set. -/
theorem normalization_fiber_equations (K : Set (AugmentedIndex → ℝ)) {s : ℕ}
    (f : MvPolynomial (Fin s) ℝ →ₐ[ℝ] (MvPolynomial AugmentedIndex ℝ ⧸ vanishingIdeal K))
    (integral : f.IsIntegral) :
    ∃ φ : Fin s → MvPolynomial AugmentedIndex ℝ,∀ j,∃ p : Polynomial (MvPolynomial (Fin s) ℝ),
      p.Monic ∧ fiberEquation φ j p∈vanishingIdeal K := by
  let q:=Ideal.Quotient.mkₐ ℝ (vanishingIdeal K)
  choose φ lift using fun i=>Ideal.Quotient.mk_surjective (f (X i))
  have comp : q.comp (bind₁ φ)=f := by ext i; simpa [q] using lift i
  refine ⟨φ,?_⟩
  intro j
  obtain ⟨p,mon,zero⟩:=integral (q (X j))
  refine ⟨p,mon,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q.toRingHom (p.eval₂ (bind₁ φ).toRingHom (X j))=0
  rw [Polynomial.hom_eval₂]
  exact (congrArg (fun F : _ →ₐ[ℝ] _=>p.eval₂ F.toRingHom (q (X j))) comp).trans zero

/-- The top formal derivative of a monic polynomial in characteristic
zero is the nonzero constant n!. -/
theorem monic_top_derivative {s : ℕ} (p : Polynomial (MvPolynomial (Fin s) ℝ)) (mon : p.Monic) :
    Polynomial.derivative^[p.natDegree] p=Polynomial.C (p.natDegree.factorial : MvPolynomial (Fin s) ℝ) := by
  have deg : (Polynomial.derivative^[p.natDegree] p).natDegree=0 := by
    have h:=Polynomial.natDegree_iterate_derivative p p.natDegree
    simpa using h
  rw [Polynomial.eq_C_of_natDegree_eq_zero deg,Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self,mon.coeff_natDegree]

/-- On any nonempty patch, a monic equation vanishing there can be
differentiated until the last identically vanishing equation has a
nonzero formal derivative at some point of that same patch. -/
theorem first_nonzero_fiber_derivative {s : ℕ} (φ : Fin s → MvPolynomial AugmentedIndex ℝ)
    (j : AugmentedIndex) (U : Set (AugmentedIndex → ℝ)) (ne : U.Nonempty)
    (p : Polynomial (MvPolynomial (Fin s) ℝ)) (mon : p.Monic)
    (zero : ∀ x∈U,eval x (fiberEquation φ j p)=0) :
    ∃ q : Polynomial (MvPolynomial (Fin s) ℝ),(∀ x∈U,eval x (fiberEquation φ j q)=0) ∧
      ∃ x∈U,eval x (fiberEquation φ j q.derivative)≠0 := by
  classical
  let P:=fun n : ℕ=>∃ x∈U,eval x (fiberEquation φ j (Polynomial.derivative^[n] p))≠0
  have ex : ∃ n,P n := by
    obtain ⟨x,hx⟩:=ne
    refine ⟨p.natDegree,x,hx,?_⟩
    rw [monic_top_derivative p mon]
    simp [fiberEquation,Nat.factorial_ne_zero]
  have atN:=Nat.find_spec ex
  have pos : Nat.find ex≠0 := by
    intro z; rw [z] at atN
    obtain ⟨x,hx,h⟩:=atN
    exact h (zero x hx)
  let k:=Nat.find ex-1
  have less : k<Nat.find ex:=Nat.sub_one_lt pos
  have succ : k+1=Nat.find ex := by dsimp [k]; omega
  refine ⟨Polynomial.derivative^[k] p,?_,?_⟩
  · intro x hx
    by_contra h
    exact Nat.find_min ex less ⟨x,hx,h⟩
  · rw [←succ] at atN
    simpa [P,Function.iterate_succ_apply'] using atN

/-- Successively refine a single nonempty principal patch of the
original set. At all its points, tangent vectors killing the normalization
readings have zero components in every slot of the finite list. -/
theorem simultaneous_tangent_patch (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    {s : ℕ} (φ : Fin s → MvPolynomial AugmentedIndex ℝ)
    (relations : ∀ j,∃ p : Polynomial (MvPolynomial (Fin s) ℝ),p.Monic ∧ fiberEquation φ j p∈vanishingIdeal K)
    (slots : Finset AugmentedIndex) :
    ∃ h : MvPolynomial AugmentedIndex ℝ,(∃ x∈K,eval x h≠0) ∧
      ∀ x∈K,eval x h≠0 → ∀ v∈realAlgebraicTangent K x,
        (∀ i,directionValue x v (φ i)=0) → ∀ j∈slots,v j=0 := by
  classical
  induction slots using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩:=ne
    exact ⟨1,⟨x,hx,by simp⟩,by simp⟩
  | @insert j slots _ ih =>
    obtain ⟨h,point,old⟩:=ih
    let U:={x∈K | eval x h≠0}
    obtain ⟨p,mon,vanish⟩:=relations j
    obtain ⟨q,hq,y,hy,dy⟩:=first_nonzero_fiber_derivative φ j U point p mon (fun x hx=>vanish x hx.1)
    refine ⟨h*fiberEquation φ j q.derivative,⟨y,hy.1,by simpa using mul_ne_zero hy.2 dy⟩,?_⟩
    intro x hx patch v tv kill i hi
    rw [map_mul,mul_ne_zero_iff] at patch
    rcases Finset.mem_insert.mp hi with rfl|rest
    · have dz:=tangent_patch_equation K h (fiberEquation φ i q) x v hx patch.1
        (fun z hz nh=>hq z ⟨hz,nh⟩) tv
      rw [fiber_direction_derivative φ i x v kill] at dz
      exact (mul_eq_zero.mp dz).resolve_left patch.2
    · exact old x hx patch.1 v tv kill i rest

end
end Ericksen.Plane
