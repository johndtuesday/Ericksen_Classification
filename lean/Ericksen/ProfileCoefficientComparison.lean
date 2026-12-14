import Ericksen.ProfileRationalEquation
namespace Ericksen.OneTwist
open Filter Topology Set Polynomial
noncomputable section

/-- Expanding the cleared residual preserves four decisive coefficients:
the constant, linear, sixth, and seventh. The other terms are included
so coefficient comparison is an identity in the polynomial ring. -/
theorem profile_residual_expansion (m n u v c : ℝ) :
    profileResidual m n u v c =
    C (-2*m^6*u)+C (-2*m^5*(-2*c+3*m*v+10*n*u))*X+
    C (-8*m^4*n*(-3*c+11*m*v+30*n*u))*X^2+
    C (-8*m^3*n^2*(-7*c+78*m*v+136*n*u))*X^3+
    C (-32*m^2*n^3*(-2*c+66*m*v+65*n*u))*X^4+
    C (-32*m*n^4*(-c+109*m*v+54*n*u))*X^5+
    C (-128*n^5*(21*m*v+4*n*u))*X^6+C (-768*n^6*v)*X^7 := by
  apply Polynomial.funext;intro x
  simp [profileResidual,profileNumerator,profileDenominator,profileSlope,derivative_add,derivative_mul,
    derivative_sub,derivative_pow,derivative_X,map_mul,map_pow,map_sub,map_add]
  ring

/-- Four scalar consequences of (D.4), checked without an external
coefficient oracle or the use of complex poles. -/
theorem profile_residual_coefficients {m n u v c : ℝ} (id : profileResidual m n u v c=0) :
    -2*m^6*u=0 ∧ -2*m^5*(-2*c+3*m*v+10*n*u)=0 ∧
    -128*n^5*(21*m*v+4*n*u)=0 ∧ -768*n^6*v=0 := by
  rw [profile_residual_expansion] at id
  have e (k : ℕ):=congrArg (fun p : ℝ[X]=>p.coeff k) id
  refine ⟨?_,?_,?_,?_⟩
  · have h:=e 0
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h ⊢ <;> exact h
  · have h:=e 1
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h ⊢ <;> exact h
  · have h:=e 6
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h ⊢ <;> exact h
  · have h:=e 7
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h ⊢ <;> exact h

/-- Once the signed root varies, a vanishing c,u,v would force the
nonzero polynomial D to vanish on its entire local image. -/
theorem exclude_zero_profile_rates {f z T : ℝ → ℝ} {m n r : ℝ} (hr : 0<r)
    (p : oneVariableProfile f z T m n 0 0 0 r) : False := by
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨fp,_,_,_,_,dz,sq,_⟩:=p 0 hz
  have zero : ∀ᶠ t in 𝓝 0,(profileDenominator m n).eval (z t)=0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    have h:=(measured_rational_profile p ht).2.2.2
    simp [profileNumerator] at h
    exact h.resolve_right (p t ht).2.2.1
  have fixed:=locally_constant_of_polynomial _ (profile_denominator_nonzero fp.ne' sq) dz.continuousAt zero
  exact (measured_rational_profile p hz).2.1 (((hasDerivAt_const 0 (z 0)).congr_of_eventuallyEq fixed).deriv)

/-- The only parameter choices for an active quadratic profile give the
two rows of the manuscript's table. In both rows c is nonzero. -/
theorem profile_parameter_cases {f z T : ℝ → ℝ} {m n u v c r : ℝ} (hr : 0<r)
    (p : oneVariableProfile f z T m n u v c r) :
    c≠0 ∧ ((n=0 ∧ m≠0 ∧ u=0 ∧ v=2*c/(3*m)) ∨ (m=0 ∧ n≠0 ∧ u=0 ∧ v=0)) := by
  obtain ⟨e₀,e₁,e₆,e₇⟩:=profile_residual_coefficients (profile_rational_identity hr p)
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨fp,_,_,_,_,_,sq,_⟩:=p 0 hz
  by_cases hn : n=0
  · subst n
    have mn : m≠0:=by intro h;simp [h,fp.ne'] at sq
    have hu : u=0:=(mul_eq_zero.mp e₀).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ mn))
    subst u
    have lin:=(mul_eq_zero.mp e₁).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ mn))
    have hv : v=2*c/(3*m):=by apply (eq_div_iff (mul_ne_zero (by norm_num) mn)).mpr;linarith
    refine ⟨?_,Or.inl ⟨rfl,mn,rfl,hv⟩⟩
    intro hc;subst c;simp only [mul_zero,zero_div] at hv;subst v;exact exclude_zero_profile_rates hr p
  · have hv : v=0:=(mul_eq_zero.mp e₇).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
    subst v
    have lin:=(mul_eq_zero.mp e₆).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
    have hu : u=0:=by
      simp only [mul_zero,zero_add] at lin
      exact (mul_eq_zero.mp lin).resolve_left (mul_ne_zero (by norm_num) hn)
    subst u
    have nc : c≠0:=by intro eq;subst c;exact exclude_zero_profile_rates hr p
    refine ⟨nc,Or.inr ⟨?_,hn,rfl,rfl⟩⟩
    by_contra hm
    have lin':=(mul_eq_zero.mp e₁).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hm))
    apply nc;linarith
end
end Ericksen.OneTwist
