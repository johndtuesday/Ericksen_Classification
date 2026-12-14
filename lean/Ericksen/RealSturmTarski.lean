import Ericksen.PolynomialIndexCancellation

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set SignType

/-- At any real root, the doubled index of the logarithmic derivative
times a test is twice its sign. Multiplicity cancels even at repeated roots
and a vanishing test contributes zero. -/
theorem logarithmic_derivative_local_index {p : Polynomial ℝ} (hp : p≠0) (q : Polynomial ℝ)
    (a : ℝ) (root : p.eval a=0) :
    localRationalIndex p (p.derivative*q) a=2*(sign (q.eval a):ℤ) := by
  let L:=(X-C a : Polynomial ℝ)
  let g:=rootUnit p a
  obtain ⟨fac,unit⟩:=root_unit_spec hp a
  have pm : 0<p.rootMultiplicity a:=(rootMultiplicity_pos hp).mpr root
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero pm.ne'
  have pf : p=L^(n+1)*g:=by simpa only [hn] using fac
  let U:=C ((n+1:ℕ):ℝ)*g+L*g.derivative
  have df : p.derivative=L^n*U:=by
    conv_lhs => rw [pf,derivative_mul,derivative_X_sub_C_pow]
    simp only [Nat.add_sub_cancel, pow_succ];dsimp only [U,L];ring
  have uf : U.eval a=((n+1:ℕ):ℝ)*g.eval a:=by simp [U,L]
  by_cases van : q.eval a=0
  · obtain ⟨w,hw⟩:=dvd_iff_isRoot.mpr (show q.IsRoot a from van)
    have dz : L^(n+1)∣p.derivative*q:=by
      refine ⟨U*w,?_⟩;rw [df,hw,pow_succ];dsimp only [L];ring
    have no : ¬(p.derivative*q≠0 ∧ (p.derivative*q).rootMultiplicity a<p.rootMultiplicity a):=by
      rintro ⟨nz,lt⟩;have le:=(le_rootMultiplicity_iff nz).mpr dz;rw [hn] at lt;omega
    rw [localRationalIndex,if_neg no,van];simp
  · have facQ : p.derivative*q=L^n*(U*q):=by rw [df,mul_assoc]
    have positive : 0<((n+1:ℕ):ℝ):=by positivity
    have un : (U*q).eval a≠0:=by rw [eval_mul,uf];exact mul_ne_zero (mul_ne_zero positive.ne' unit) van
    obtain ⟨nz,m,uq⟩:=root_unit_of_factor a n (U*q) un
    rw [←facQ] at nz m uq
    have lr : (p.derivative*q).rootMultiplicity a<p.rootMultiplicity a:=by rw [m,hn];omega
    have r : polyRightSign (p.derivative*q) a=polyRightSign p a*(sign (q.eval a):ℤ):=by
      simp only [polyRightSign,uq,eval_mul,uf,sign_mul,sign_pos positive,one_mul,SignType.coe_mul,g]
    have sqr : polyRightSign p a*polyRightSign p a=1:=by
      rcases lt_or_gt_of_ne unit with neg|pos
      · simp [polyRightSign,sign_neg neg]
      · simp [polyRightSign,sign_pos pos]
    have parity : ((-1:ℤ)^n)*((-1:ℤ)^n)=1:=by rw [←mul_pow];norm_num
    rw [localRationalIndex,if_pos ⟨nz,lr⟩]
    simp only [polyLeftSign,r,m,hn,pow_succ]
    calc
      _ = (1+((-1:ℤ)^n)*((-1:ℤ)^n))*(polyRightSign p a*polyRightSign p a)*(sign (q.eval a):ℤ) := by ring
      _ = _ := by rw [parity,sqr];ring

/-- The exact numerical Sturm–Tarski identity over the real numbers, with
distinct real roots, arbitrary real coefficients and an explicit adequate
degree budget for the fraction-free recurrence. -/
theorem real_sturm_tarski : realSturmTarskiIdentity := by
  intro p q k enough
  rw [index_steps_eq_whole k p (p.derivative*q) enough]
  by_cases hp : p=0
  · simp [hp,wholeRationalIndex,realRootQuery]
  unfold wholeRationalIndex realRootQuery
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a ha=>logarithmic_derivative_local_index hp q a
    ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp ha)))

/-- Finite polynomial coefficient signs determine arbitrary parametric
signed real-root queries. No projection or real-algebraic axiom is assumed. -/
theorem real_parametric_root_queries : parametricRootQueries :=
  root_queries_of_sturm_tarski real_sturm_tarski

/-- One-coordinate real projection for arbitrary finite Boolean sign
descriptions, including singular and degree-dropping parameter fibers. -/
theorem real_single_sign_projection : singleSignProjection :=
  single_projection_of_root_queries real_parametric_root_queries

/-- The compact basic-closed polynomial power inequality of Stage 9. -/
theorem real_compact_polynomial_power : compactBasicClosedPower :=
  compact_power_of_single_projection real_single_sign_projection

end
end Ericksen.Plane.Dilation
