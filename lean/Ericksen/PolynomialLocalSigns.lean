import Ericksen.ParametricIndexControl

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set Filter Topology SignType

/-- The polynomial unit remaining after division by the full power of
the local linear factor. The zero input uses the zero polynomial. -/
def rootUnit (p : Polynomial ℝ) (a : ℝ) : Polynomial ℝ :=
  if h : p=0 then 0 else Classical.choose (p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h a)

/-- Exact factorization and nonvanishing of the local unit at the point. -/
theorem root_unit_spec {p : Polynomial ℝ} (hp : p≠0) (a : ℝ) :
    p=(X-C a)^(p.rootMultiplicity a)*rootUnit p a ∧ (rootUnit p a).eval a≠0 := by
  obtain ⟨fac,nz⟩:=Classical.choose_spec (p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a)
  simpa [rootUnit,hp,dvd_iff_isRoot,IsRoot] using And.intro fac nz

/-- Any factorization with a unit at the marked real point uniquely recovers
both the multiplicity and the entire residual polynomial. -/
theorem root_unit_of_factor (a : ℝ) (n : ℕ) (g : Polynomial ℝ) (unit : g.eval a≠0) :
    let p:=(X-C a)^n*g
    p≠0 ∧ p.rootMultiplicity a=n ∧ rootUnit p a=g := by
  intro p
  have ng : g≠0:=by rintro rfl;simp at unit
  have np : p≠0:=mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) ng
  have m : p.rootMultiplicity a=n:=by
    dsimp [p];rw [rootMultiplicity_mul np,rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero unit,add_zero]
  have fac:=(root_unit_spec np a).1
  rw [m] at fac
  exact ⟨np,m,mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero a)) fac.symm⟩

/-- Integer sign on the right of a real point. -/
def polyRightSign (p : Polynomial ℝ) (a : ℝ) : ℤ := sign ((rootUnit p a).eval a)

/-- Integer sign on the left of a real point, including the multiplicity parity. -/
def polyLeftSign (p : Polynomial ℝ) (a : ℝ) : ℤ := (-1)^(p.rootMultiplicity a)*polyRightSign p a

/-- One-sided signs agree with the actual polynomial signs on punctured
one-sided neighborhoods. -/
theorem polynomial_sided_signs {p : Polynomial ℝ} (hp : p≠0) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a,(sign (p.eval t):ℤ)=polyRightSign p a) ∧
    (∀ᶠ t in 𝓝[<] a,(sign (p.eval t):ℤ)=polyLeftSign p a) := by
  obtain ⟨fac,u⟩:=root_unit_spec hp a
  have same:=continuous_local_sign (rootUnit p a).continuousAt u
  constructor
  · filter_upwards [same.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht (ta : a<t)
    conv_lhs => rw [fac]
    simp [sign_mul,sign_pow,sign_pos (sub_pos.mpr ta),ht,polyRightSign]
  · filter_upwards [same.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht (ta : t<a)
    conv_lhs => rw [fac]
    simp [sign_mul,sign_pow,sign_neg (sub_neg.mpr ta),ht,polyLeftSign,polyRightSign]

/-- Sided signs multiply, even if either factor has a repeated root. -/
theorem polynomial_product_signs {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0) (a : ℝ) :
    polyRightSign (p*q) a=polyRightSign p a*polyRightSign q a ∧
    polyLeftSign (p*q) a=polyLeftSign p a*polyLeftSign q a := by
  have prod:=polynomial_sided_signs (mul_ne_zero hp hq) a
  have P:=polynomial_sided_signs hp a
  have Q:=polynomial_sided_signs hq a
  constructor
  · obtain ⟨t,e,f,g⟩:=(prod.1.and (P.1.and Q.1)).exists
    rw [←e,←f,←g,eval_mul,sign_mul,SignType.coe_mul]
  · obtain ⟨t,e,f,g⟩:=(prod.2.and (P.2.and Q.2)).exists
    rw [←e,←f,←g,eval_mul,sign_mul,SignType.coe_mul]

end
end Ericksen.Plane.Dilation
