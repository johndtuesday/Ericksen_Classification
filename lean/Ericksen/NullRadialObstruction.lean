import Ericksen.PhysicalNullBoundary
namespace Ericksen.OneTwist
noncomputable section
open Set Polynomial

/-- On a positive open radial interval, a sum of the constant, inverse square
root, and inverse radius terms cannot have square equal to a nonzero multiple
of radius squared. No sign or regularity of the original radial field is assumed. -/
theorem null_radial_power_obstruction {a b Λ h k C₀ : ℝ} (pa : 0≤a) (ab : a<b)
    (law : ∀ x ∈ Ioo a b, (Λ+h/Real.sqrt x+k/x)^2=C₀*x^2) : C₀=0 := by
  let P : Polynomial ℝ := C C₀ * X^8 - C (Λ^2)*X^4 - C (2*Λ*h)*X^3
    - C (h^2+2*Λ*k)*X^2 - C (2*h*k)*X - C (k^2)
  have gap := Real.sqrt_lt_sqrt pa ab
  have vanish : P=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite gap).mono
    intro t ht
    have tp : 0<t := (Real.sqrt_nonneg a).trans_lt ht.1
    have mem : t^2∈Ioo a b := by
      constructor
      · nlinarith [Real.sq_sqrt pa, mul_pos (sub_pos.mpr ht.1) (add_pos_of_pos_of_nonneg tp (Real.sqrt_nonneg a))]
      · nlinarith [Real.sq_sqrt (pa.trans ab.le), mul_pos (sub_pos.mpr ht.2) (add_pos (tp.trans ht.2) tp)]
    have e := law (t^2) mem
    rw [Real.sqrt_sq tp.le] at e
    have cleared : (Λ*t^2+h*t+k)^2=C₀*t^8 := by
      calc
        _ = ((Λ+h/t+k/t^2)*t^2)^2 := by congr 1; field_simp [tp.ne']; ring
        _ = _ := by rw [mul_pow,e]; ring
    simp [Polynomial.IsRoot,P]; linear_combination -cleared
  have coeff := congrArg (fun p : Polynomial ℝ => p.coeff 8) vanish
  simp only [P,Polynomial.coeff_sub,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,
    Polynomial.C_mul_X_eq_monomial,Polynomial.coeff_C, Polynomial.coeff_zero] at coeff
  simpa using coeff

/-- The two reduced consequences of (N3) and (N5) contradict each other on
a single radial interval at one fixed time and height with nonzero curvature,
nonzero profile value, and nonzero spectral coefficient. -/
theorem null_reduced_curvature_impossible {a b ν K F Λ h k : ℝ} (pa : 0≤a) (ab : a<b)
    (nu : ν≠0) (curv : K≠0) (profile : F≠0) (U : ℝ → ℝ)
    (square : ∀ x∈Ioo a b,U x ^ 2=(4*ν*K/(3*F))*x^2)
    (expansion : ∀ x∈Ioo a b,U x=Λ+h/Real.sqrt x+k/x) : False := by
  have nz : 4*ν*K/(3*F)≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nu) curv)
    (mul_ne_zero (by norm_num) profile)
  exact nz (null_radial_power_obstruction pa ab (fun x hx => (expansion x hx) ▸ square x hx))

end
end Ericksen.OneTwist
