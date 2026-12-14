import Ericksen.CentralRowIdentities

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Place q in its six slots with both other blocks zero. -/
def centralPoint {R : Type*} [Zero R] (q : Fin 6 → R) : Fin 17 → R :=
  Fin.append (Fin.append (0 : Fin 9 → R) q) (0 : Fin 2 → R)

/-- A polynomial over the real coefficient ring representing each of the 45
central residuals. It is obtained by substituting in the ambient polynomial. -/
def centralPolynomial (d : V) (j : Fin 45) : Poly 6 :=
  aeval (centralPoint (X : Fin 6 → Poly 6)) (thirdDebt d (geometricRhs d) (thirdComplement j))

/-- Algebraic substitution commutes with evaluation in an arbitrary real algebra. -/
theorem fibre_substitute {n m : ℕ} (x : Fin n → A) (u : Fin m → Poly n) (p : Poly m) :
    aeval x (aeval u p)=aeval (fun j => aeval x (u j)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q h g => simp only [map_add,h,g]
  | mul_X p j h => simp only [map_mul,aeval_X,h]

/-- The 45 central rows specialize functorially, including to nested jets. -/
theorem central_polynomial_eval (d : V) (q : Fin 6 → A) (j : Fin 45) :
    aeval q (centralPolynomial d j)=centralResidual d q j := by
  have e : (fun k => aeval q (centralPoint (X : Fin 6 → Poly 6) k))=centralPoint q := by
    funext k; induction k using @Fin.addCases 15 2 with
    | right k => simp [centralPoint]
    | left k => induction k using @Fin.addCases 9 6 <;> simp [centralPoint]
  rw [centralPolynomial,fibre_substitute,e,fibre_debt_correct]
  have b : (centralPoint q ∘ into17) ∘ into15=0 := by funext k; simp [centralPoint,Function.comp_def,into17,into15]
  have h : fibreK d (centralPoint q)=centralK d q := by
    funext s; rw [fibre_k_central d _ b]; congr 2; funext k; simp [centralPoint,Function.comp_def,qIndex,into17]
  simp [fibreDebt,centralResidual,h]

/-- Substitute three zeros into the q chart after evaluating the ambient rows. -/
def outerQ {R : Type*} [Zero R] (q : Fin 6 → R) : Fin 6 → R := ![q 0,0,0,q 3,0,q 5]

private theorem outerQ_eval (q : Fin 6 → A) :
    (fun k => aeval q (outerQ (X : Fin 6 → Poly 6) k))=outerQ q := by
  funext k; fin_cases k <;> simp [outerQ]

/-- The singly restricted polynomial for the three final q-squares. -/
def outerCentralPolynomial (d : V) (i : Fin 45) : Poly 6 :=
  aeval (outerQ (X : Fin 6 → Poly 6)) (centralPolynomial d i)

theorem outer_central_eval (d : V) (q : Fin 6 → A) (i : Fin 45) :
    aeval q (outerCentralPolynomial d i)=centralResidual d (outerQ q) i := by
  rw [outerCentralPolynomial,fibre_substitute,outerQ_eval,central_polynomial_eval]


/-- Scalar extension of central residual 0 to every commutative real algebra. -/
theorem central_formula_0 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    centralResidual d q 0=(-(2 * (q 1) * ((6 * (q 0)) - ((q 4) * (algebraMap ℝ A (ratio d)))))) := by
  have identity : centralPolynomial d 0=(-(2 * (X (1 : Fin 6) : Poly 6) * ((6 * (X (0 : Fin 6) : Poly 6)) - ((X (4 : Fin 6) : Poly 6) * (C (ratio d) : Poly 6))))) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval]
    simpa only [] using (real_central_row_0 d spec x)
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval] using h

/-- Scalar extension of central residual 11 to every commutative real algebra. -/
theorem central_formula_11 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    (algebraMap ℝ A (ratio d)+1)*centralResidual d q 11=(4 * (q 2) * ((3 * (q 0)) - ((q 4) * (algebraMap ℝ A (ratio d))))) := by
  have identity : (C (ratio d)+1)*centralPolynomial d 11=(4 * (X (2 : Fin 6) : Poly 6) * ((3 * (X (0 : Fin 6) : Poly 6)) - ((X (4 : Fin 6) : Poly 6) * (C (ratio d) : Poly 6)))) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval]
    simpa only [] using (real_central_row_11 d spec x)
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval] using h

/-- Scalar extension of central residual 8 to every commutative real algebra. -/
theorem central_formula_8 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    centralResidual d q 8=((((q 1) ^ 2) * ((8 * (algebraMap ℝ A (ratio d))) + 8)) + (4 * ((q 2) ^ 2)) - ((algebraMap ℝ A (ratio d)) * ((q 4) ^ 2) * ((algebraMap ℝ A (ratio d)) + 1))) := by
  have identity : centralPolynomial d 8=((((X (1 : Fin 6) : Poly 6) ^ 2) * ((8 * (C (ratio d) : Poly 6)) + 8)) + (4 * ((X (2 : Fin 6) : Poly 6) ^ 2)) - ((C (ratio d) : Poly 6) * ((X (4 : Fin 6) : Poly 6) ^ 2) * ((C (ratio d) : Poly 6) + 1))) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval]
    simpa only [] using (real_central_row_8 d spec x)
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval] using h

/-- Scalar extension of central residual 14 to every commutative real algebra. -/
theorem central_formula_14 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    (algebraMap ℝ A (ratio d)+1)*centralResidual d q 14=((((q 1) ^ 2) * ((4 * (algebraMap ℝ A (ratio d))) + 4)) + (8 * ((q 2) ^ 2)) + ((algebraMap ℝ A (ratio d)) * ((q 4) ^ 2) * ((algebraMap ℝ A (ratio d)) + 1))) := by
  have identity : (C (ratio d)+1)*centralPolynomial d 14=((((X (1 : Fin 6) : Poly 6) ^ 2) * ((4 * (C (ratio d) : Poly 6)) + 4)) + (8 * ((X (2 : Fin 6) : Poly 6) ^ 2)) + ((C (ratio d) : Poly 6) * ((X (4 : Fin 6) : Poly 6) ^ 2) * ((C (ratio d) : Poly 6) + 1))) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval]
    simpa only [] using (real_central_row_14 d spec x)
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval] using h

/-- Scalar extension of central residual 33 to every commutative real algebra. -/
theorem central_formula_33 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    centralResidual d (outerQ q) 33=(8 * ((q 0) ^ 2)) := by
  have identity : outerCentralPolynomial d 33=(8 * ((X (0 : Fin 6) : Poly 6) ^ 2)) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval]
    simpa only [outerQ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.cons_val_fin_one,Matrix.head_cons] using (real_central_row_33 d spec (outerQ x) (by rfl) (by rfl) (by rfl))
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval] using h

/-- Scalar extension of central residual 37 to every commutative real algebra. -/
theorem central_formula_37 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    centralResidual d (outerQ q) 37=(8 * ((q 3) ^ 2)) := by
  have identity : outerCentralPolynomial d 37=(8 * ((X (3 : Fin 6) : Poly 6) ^ 2)) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval]
    simpa only [outerQ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.cons_val_fin_one,Matrix.head_cons] using (real_central_row_37 d spec (outerQ x) (by rfl) (by rfl) (by rfl))
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval] using h

/-- Scalar extension of central residual 44 to every commutative real algebra. -/
theorem central_formula_44 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    centralResidual d (outerQ q) 44=(8 * ((q 5) ^ 2)) := by
  have identity : outerCentralPolynomial d 44=(8 * ((X (5 : Fin 6) : Poly 6) ^ 2)) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval]
    simpa only [outerQ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.cons_val_fin_one,Matrix.head_cons] using (real_central_row_44 d spec (outerQ x) (by rfl) (by rfl) (by rfl))
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,outer_central_eval] using h

/-- Scalar extension of central residual 22 to every commutative real algebra. -/
theorem central_formula_22 (d : V) (spec : Spectrum d) (q : Fin 6 → A) :
    (algebraMap ℝ A (ratio d)+1)*centralResidual d q 22=((((q 1) ^ 2) * ((-(4 * (algebraMap ℝ A (ratio d)))) - 4)) + (4 * ((q 2) ^ 2)) + (2 * (algebraMap ℝ A (ratio d)) * ((q 4) ^ 2) * ((algebraMap ℝ A (ratio d)) + 1))) := by
  have identity : (C (ratio d)+1)*centralPolynomial d 22=((((X (1 : Fin 6) : Poly 6) ^ 2) * ((-(4 * (C (ratio d) : Poly 6))) - 4)) + (4 * ((X (2 : Fin 6) : Poly 6) ^ 2)) + (2 * (C (ratio d) : Poly 6) * ((X (4 : Fin 6) : Poly 6) ^ 2) * ((C (ratio d) : Poly 6) + 1))) := by
    apply MvPolynomial.funext
    intro x
    change aeval x _=aeval x _
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval]
    simpa only [] using (real_central_row_22 d spec x)
  have h:=congrArg (aeval q) identity
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_one,map_ofNat,aeval_X,aeval_C,central_polynomial_eval] using h


/-- The seven unprolonged central rows now force all six q slots to vanish
at every compatible complex state with zero brackets. -/
theorem central_free_block_zero {d : V} (spec : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) (br : complexBrackets x=0) : complexQ x=0 := by
  let q:=complexQ x
  let r:ℂ:=ratio d
  obtain ⟨nr0,ng0⟩:=ratio_units spec
  have nr : r≠0 := by dsimp [r]; exact_mod_cast nr0
  have ng : r+1≠0 := by dsimp [r]; exact_mod_cast ng0
  have z (j : Fin 45) : centralResidual d q j=0 := central_quadrics_zero hx br j
  have a:=central_formula_0 d spec q; have b:=central_formula_11 d spec q
  have c:=central_formula_8 d spec q; have e:=central_formula_14 d spec q
  simp only [z,mul_zero] at a b c e
  have castR : (algebraMap ℝ ℂ) (ratio d)=r := rfl
  simp only [castR] at a b c e
  obtain ⟨h4,h1,h2⟩:=Ericksen.G.zeroBracketRows r (q 0) (q 1) (q 2) (q 4) nr ng
    (by linear_combination a/2) (by linear_combination -b/4)
    (by linear_combination -c) (by linear_combination -e)
  have cut : outerQ q=q := by funext j; fin_cases j <;> first | rfl | exact h1.symm | exact h2.symm | exact h4.symm
  have f:=central_formula_33 d spec q; have g:=central_formula_37 d spec q; have k:=central_formula_44 d spec q
  simp only [cut,z] at f g k
  have kill (v : ℂ) (e : 0=8*v^2) : v=0 := pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))
  funext j; fin_cases j <;> first | exact h1 | exact h2 | exact h4 | exact kill _ f | exact kill _ g | exact kill _ k

end
end Ericksen.Plane
