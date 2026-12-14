import Ericksen.RootQueryProjection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Polynomial SignType

/-- Fraction-free removal of one leading term of the numerator. The indices
can be supplied from the specialized degrees, allowing coefficientwise specialization. -/
def indexCancel {R : Type} [CommRing R] (p q : Polynomial R) (m n : ℕ) : Polynomial R :=
  C ((p.coeff m)^2)*q-C (p.coeff m*q.coeff n)*X^(n-m)*p

/-- Positive fraction-free leading-term cancellation commutes with all
parameter specializations at the selected indices. -/
theorem index_cancel_specialize {ι : Type} (u : ι→ℝ) (p q : Polynomial (MvPolynomial ι ℝ)) (m n : ℕ) :
    specializeFiber u (indexCancel p q m n)=indexCancel (specializeFiber u p) (specializeFiber u q) m n := by
  simp [indexCancel,specializeFiber,Polynomial.coeff_map]

/-- With a nonzero divisor and numerator, cancellation either annihilates
the numerator or strictly reduces its natural degree. -/
theorem index_cancel_degree {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0) (h : p.natDegree≤q.natDegree) :
    let r:=indexCancel p q p.natDegree q.natDegree
    r=0 ∨ r.natDegree<q.natDegree := by
  let r:=indexCancel p q p.natDegree q.natDegree
  by_cases zr : r=0
  · exact Or.inl zr
  right
  have cp:=leadingCoeff_ne_zero.mpr hp
  have cq:=leadingCoeff_ne_zero.mpr hq
  let A:=C (p.leadingCoeff^2)*q
  let B:=C (p.leadingCoeff*q.leadingCoeff)*X^(q.natDegree-p.natDegree)*p
  have na : A.natDegree=q.natDegree:=by simp [A,natDegree_mul,cp,cq,hq]
  have nb : B.natDegree=q.natDegree:=by
    dsimp [B];rw [natDegree_mul _ hp,natDegree_mul _ (pow_ne_zero _ X_ne_zero)]
    · simp only [natDegree_C,natDegree_X_pow,zero_add,Nat.sub_add_cancel h]
    · exact C_ne_zero.mpr (mul_ne_zero cp cq)
    · exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero cp cq)) (pow_ne_zero _ X_ne_zero)
  have az : A≠0:=mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ cp)) hq
  have bz : B≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero cp cq)) (pow_ne_zero _ X_ne_zero)) hp
  have lc : A.leadingCoeff=B.leadingCoeff:=by simp [A,B,leadingCoeff_mul,pow_two];ring
  have lt:=Polynomial.degree_sub_lt (show A.degree=B.degree by rw [degree_eq_natDegree az,degree_eq_natDegree bz,na,nb]) az lc
  have rep : r=A-B:=rfl
  change r.natDegree<q.natDegree
  rw [←na,←Nat.cast_lt (α:=WithBot ℕ),←degree_eq_natDegree zr,←degree_eq_natDegree az,rep]
  exact lt

/-- Endpoint sign of a product at plus infinity minus its sign at minus
infinity, in terms of the degrees and leading signs. -/
def indexEndpoint (p q : Polynomial ℝ) : ℤ :=
  (sign p.leadingCoeff:ℤ)*(sign q.leadingCoeff:ℤ)*(1-(-1)^(p.natDegree+q.natDegree))

/-- A bounded signed Euclidean recurrence. A swap contributes the endpoint
difference. A cancellation uses a strictly positive leading-coefficient square. -/
def indexSteps : ℕ→Polynomial ℝ→Polynomial ℝ→ℤ
  | 0,_,_=>0
  | k+1,p,q=>if p=0 ∨ q=0 then 0 else if p.natDegree≤q.natDegree then
      indexSteps k p (indexCancel p q p.natDegree q.natDegree)
    else indexEndpoint p q-indexSteps k q p

/-- A uniform step budget for a degree pair, with an extra step when the
next operation is a swap. -/
def indexBudget (p q : Polynomial ℝ) : ℕ :=
  2*(p.natDegree+q.natDegree)+1+(if q.natDegree<p.natDegree then 1 else 0)

/-- Increasing any adequate budget leaves the signed recurrence unchanged,
also when a cancellation produces zero or a common factor is present. -/
theorem index_steps_stable (k : ℕ) (p q : Polynomial ℝ) (enough : indexBudget p q≤k) :
    indexSteps (k+1) p q=indexSteps k p q := by
  induction k generalizing p q with
  | zero=>simp [indexBudget] at enough
  | succ k ih=>
    by_cases z : p=0 ∨ q=0
    · simp [indexSteps,z]
    by_cases le : p.natDegree≤q.natDegree
    · conv_lhs => rw [indexSteps,if_neg z,if_pos le]
      conv_rhs => rw [indexSteps,if_neg z,if_pos le]
      let r:=indexCancel p q p.natDegree q.natDegree
      rcases index_cancel_degree (fun h=>z (Or.inl h)) (fun h=>z (Or.inr h)) le with e|lt
      · change indexSteps (k+1) p r=indexSteps k p r
        rw [show r=0 from e];cases k <;> simp [indexSteps]
      · apply ih
        change indexBudget p r≤k
        change r.natDegree<q.natDegree at lt
        unfold indexBudget at *;split_ifs at * <;> omega
    · conv_lhs => rw [indexSteps,if_neg z,if_neg le]
      conv_rhs => rw [indexSteps,if_neg z,if_neg le]
      rw [ih q p (by unfold indexBudget at *;split_ifs at * <;> omega)]

end
end Ericksen.Plane.Dilation
