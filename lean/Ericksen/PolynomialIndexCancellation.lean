import Ericksen.PolynomialIndexReciprocity

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set SignType

/-- Adding a polynomial multiple of the denominator and multiplying the
numerator by a positive constant preserve each local pole index, also at
multiple and common roots. -/
theorem local_index_add_multiple {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0)
    (a c : ℝ) (pc : 0<c) (T : Polynomial ℝ) :
    localRationalIndex p (C c*q+p*T) a=localRationalIndex p q a := by
  let m:=p.rootMultiplicity a
  let n:=q.rootMultiplicity a
  let L:=(X-C a : Polynomial ℝ)
  let r:=C c*q+p*T
  obtain ⟨pf,pu⟩:=root_unit_spec hp a
  obtain ⟨qf,qu⟩:=root_unit_spec hq a
  by_cases less : n<m
  · let g:=C c*rootUnit q a+L^(m-n)*rootUnit p a*T
    have poweq : L^n*L^(m-n)=L^m:=by rw [←pow_add,Nat.add_sub_of_le less.le]
    have fac : r=L^n*g:=by
      change C c*q+p*T=_
      conv_lhs => rw [qf,pf]
      change C c*(L^n*rootUnit q a)+(L^m*rootUnit p a)*T=_
      rw [←poweq];dsimp only [g];ring
    have val : g.eval a=c*(rootUnit q a).eval a:=by simp [g,L,zero_pow (Nat.sub_ne_zero_of_lt less)]
    have ug:=root_unit_of_factor a n g (show g.eval a≠0 by rw [val];exact mul_ne_zero pc.ne' qu)
    rw [←fac] at ug
    have sign : polyRightSign r a=polyRightSign q a:=by
      simp only [polyRightSign,ug.2.2,val,sign_mul,sign_pos pc,one_mul]
    change localRationalIndex p r a=_
    have lr : r.rootMultiplicity a<p.rootMultiplicity a:=by rw [ug.2.1];exact less
    unfold localRationalIndex
    rw [if_pos ⟨ug.1,lr⟩,if_pos ⟨hq,less⟩]
    simp only [polyLeftSign,ug.2.1,sign,n]
  · have le : m≤n:=le_of_not_gt less
    have divq : L^m∣q:=(le_rootMultiplicity_iff hq).mp le
    have divp : L^m∣p:=p.pow_rootMultiplicity_dvd a
    have divr : L^m∣r:=dvd_add (dvd_mul_of_dvd_right divq _) (dvd_mul_of_dvd_left divp _)
    change localRationalIndex p r a=_
    by_cases zr : r=0
    · simp [localRationalIndex,zr,show ¬q.rootMultiplicity a<p.rootMultiplicity a from less]
    · have ge : m≤r.rootMultiplicity a:=(le_rootMultiplicity_iff zr).mpr divr
      simp [localRationalIndex,show ¬r.rootMultiplicity a<p.rootMultiplicity a from not_lt.mpr ge,
        show ¬q.rootMultiplicity a<p.rootMultiplicity a from less]

/-- A fraction-free cancellation step preserves the whole real index. -/
theorem whole_index_cancel {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0) :
    wholeRationalIndex p (indexCancel p q p.natDegree q.natDegree)=wholeRationalIndex p q := by
  let T:= -C (p.leadingCoeff*q.leadingCoeff)*X^(q.natDegree-p.natDegree)
  have eq : indexCancel p q p.natDegree q.natDegree=C (p.leadingCoeff^2)*q+p*T:=by
    unfold indexCancel T;rw [coeff_natDegree,coeff_natDegree];ring
  rw [eq];unfold wholeRationalIndex
  exact Finset.sum_congr rfl (fun a _=>local_index_add_multiple hp hq a _ (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hp)) T)

/-- The signed recurrence computes the doubled Cauchy index for any adequate
step budget, with both zero-polynomial conventions made explicit. -/
theorem index_steps_eq_whole (k : ℕ) (p q : Polynomial ℝ) (enough : indexBudget p q≤k) :
    indexSteps k p q=wholeRationalIndex p q := by
  induction k generalizing p q with
  | zero=>simp [indexBudget] at enough
  | succ k ih=>
    by_cases hp : p=0
    · simp [hp,indexSteps,wholeRationalIndex]
    by_cases hq : q=0
    · simp [hq,indexSteps,wholeRationalIndex,localRationalIndex]
    rw [indexSteps,if_neg (not_or.mpr ⟨hp,hq⟩)]
    by_cases le : p.natDegree≤q.natDegree
    · rw [if_pos le,←whole_index_cancel hp hq]
      let r:=indexCancel p q p.natDegree q.natDegree
      rcases index_cancel_degree hp hq le with z|lt
      · change indexSteps k p r=wholeRationalIndex p r
        rw [show r=0 from z];cases k <;> simp [indexSteps,wholeRationalIndex,localRationalIndex]
      · apply ih
        change indexBudget p r≤k
        change r.natDegree<q.natDegree at lt
        unfold indexBudget at *;split_ifs at * <;> omega
    · rw [if_neg le,ih q p (by unfold indexBudget at *;split_ifs at * <;> omega)]
      linarith [whole_index_reciprocity hp hq]

end
end Ericksen.Plane.Dilation
