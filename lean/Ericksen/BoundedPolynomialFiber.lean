import Ericksen.PolynomialFiberSamples

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial SignType Set

/-- Clear the positive denominator of the whole-line parameterization without
specializing the coefficient polynomials or assuming constant fiber degree. -/
def boundedFiberPolynomial {R : Type} [CommRing R] (p : Polynomial R) : Polynomial R :=
  ∑ i∈Finset.range (p.natDegree+1),C (p.coeff i)*X^i*(1-X^2)^(p.natDegree-i)

/-- Denominator clearing under an arbitrary real specialization, including
specializations where the degree drops or the polynomial becomes zero. -/
theorem bounded_fiber_evaluation {R : Type} [CommRing R] (p : Polynomial R) (u : R→+*ℝ)
    {t : ℝ} (ht : t∈Ioo (-1:ℝ) 1) :
    ((boundedFiberPolynomial p).map u).eval t=(1-t^2)^p.natDegree*(p.map u).eval (t/(1-t^2)) := by
  have pos : 0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])]
  rw [Polynomial.eval_map,Polynomial.eval_map]
  have expand : eval₂ u (t/(1-t^2)) p = ∑ i∈Finset.range (p.natDegree+1),u (p.coeff i)*(t/(1-t^2))^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [eval₂_finset_sum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rw [expand,Finset.mul_sum]
  simp only [boundedFiberPolynomial,eval₂_finset_sum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_sub,eval₂_one]
  apply Finset.sum_congr rfl;intro i hi
  have h : i≤p.natDegree:=by have h := Finset.mem_range.mp hi;omega
  conv_rhs => rw [show p.natDegree=p.natDegree-i+i from (Nat.sub_add_cancel h).symm,pow_add,div_pow]
  field_simp [pos.ne'] <;> ring

/-- Sign preservation when the free scalar coordinate is selected as the
univariate variable and transported to the open interval. -/
theorem bounded_option_sign {ι : Type} (p : MvPolynomial (Option ι) ℝ) (u : ι→ℝ) {t : ℝ}
    (ht : t∈Ioo (-1:ℝ) 1) :
    sign (((boundedFiberPolynomial (MvPolynomial.optionEquivLeft ℝ ι p)).map (MvPolynomial.eval u)).eval t) =
      sign (MvPolynomial.eval (Option.elim' (t/(1-t^2)) u) p) := by
  rw [bounded_fiber_evaluation _ _ ht]
  have eq : Option.elim' (t/(1-t^2)) u=(fun z=>Option.elim z (t/(1-t^2)) u):=by funext z;cases z <;> rfl
  rw [eq,MvPolynomial.optionEquivLeft_elim_eval,sign_mul]
  have pos : 0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [ht.1])]
  rw [sign_pos (pow_pos pos _),one_mul]

/-- Adjoin both ends of the bounded interval to a finite family of walls.
A subset can be chosen anew in each fiber. -/
def fiberWallPolynomial {R ι : Type} [CommRing R] (F : Finset ι) (f : ι→Polynomial R) : Polynomial R :=
  (X-1)*(X+1)*∏ i∈F,f i

/-- In each real fiber, some subset of the original tests yields a nonzero
sampling polynomial. Its distinct real roots meet the chosen joint sign
condition in the open interval. No degree or discriminant stratum is required. -/
theorem subset_root_sign_sample {ι : Type} (F : Finset ι) (f : ι→Polynomial ℝ)
    {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    ∃ A⊆F,∃ t∈Ioo (-1:ℝ) 1,
      let H:=fiberWallPolynomial A f
      t∈(H*H.derivative).roots.toFinset ∧ ∀ i∈F,sign ((f i).eval t)=sign ((f i).eval x) := by
  classical
  let A:=F.filter (fun i=>f i≠0)
  let H:=fiberWallPolynomial A f
  have nz0 : (X-1:Polynomial ℝ)≠0:=by intro z;have h:=congrArg (eval 0) z;norm_num at h
  have nz1 : (X+1:Polynomial ℝ)≠0:=by intro z;have h:=congrArg (eval 0) z;norm_num at h
  have hn : H≠0:=mul_ne_zero (mul_ne_zero nz0 nz1) (Finset.prod_ne_zero_iff.mpr (fun i hi=>(Finset.mem_filter.mp hi).2))
  have left : H.eval (-1)=0:=by simp [H,fiberWallPolynomial]
  have right : H.eval 1=0:=by simp [H,fiberWallPolynomial]
  have der : H.derivative≠0:=by
    intro z
    have hc:=Polynomial.eq_C_of_derivative_eq_zero z
    rw [hc,eval_C] at right
    exact hn (hc.trans (by rw [right,C_0]))
  obtain ⟨t,ht,root,pattern⟩:=bounded_fiber_sign_sample F f H left right (by
    intro i hi nz s zs
    have h : (∏ j∈A,(f j).eval s)=0:=Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hi,nz⟩) zs
    simp [H,fiberWallPolynomial,Polynomial.eval_prod,h]) hx
  exact ⟨A,Finset.filter_subset ..,t,ht,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hn der)).mpr root),pattern⟩

end
end Ericksen.Plane.Dilation
