import Ericksen.PhysicalNullBoundary
namespace Ericksen.OneTwist
noncomputable section
open Set

/-- A real function with zero ordinary derivative throughout an open interval
takes its value at any chosen point throughout that interval. -/
theorem null_interval_constant {a b p : ℝ} {f : ℝ → ℝ} (base : p ∈ Ioo a b)
    (h : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : ∀ x ∈ Ioo a b, f x = f p :=
  fun _ hx => isOpen_Ioo.eqOn_of_deriv_eq (g := fun _ => f p) isPreconnected_Ioo
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun x hx => (h x hx).deriv.trans (deriv_const _ _).symm) base rfl hx

/-- At fixed time the area-transport equation integrates to (N2). The two
inputs are the vertical derivative of the potential and its horizontal
derivative as prescribed by transport on the positive open rectangle. -/
theorem null_transport_potential {a b u v d : ℝ} (pa : 0 ≤ a) (ab : a<b) (uv : u<v)
    (w s : ℝ → ℝ → ℝ)
    (vertical : ∀ x∈Ioo a b, ∀ z∈Ioo u v, HasDerivAt (w x) (s x z) z)
    (transport : ∀ x∈Ioo a b, ∀ z∈Ioo u v,
      HasDerivAt (fun y => s y z) ((-d/x-s x z)/(2*x)) x) :
    ∃ F G : ℝ → ℝ, ∀ x∈Ioo a b, ∀ z∈Ioo u v,
      w x z = d*z/x + F z/Real.sqrt x + G x := by
  obtain ⟨p,hp⟩ := exists_between ab
  obtain ⟨q,hq⟩ := exists_between uv
  let F := fun z => Real.sqrt p * (w p z - d*z/p)
  let R := fun x z => w x z - d*z/x - F z/Real.sqrt x
  refine ⟨F,fun x => R x q,?_⟩
  intro x hx z hz
  have ps : 0 < p := pa.trans_lt hp.1
  have xs : 0 < x := pa.trans_lt hx.1
  have first (t : ℝ) (ht : t∈Ioo u v) :
      Real.sqrt x * s x t - d/Real.sqrt x = Real.sqrt p*s p t - d/Real.sqrt p := by
    apply null_interval_constant (f := fun y => Real.sqrt y*s y t - d/Real.sqrt y) hp _ x hx
    intro y hy
    have pos := pa.trans_lt hy.1
    have root := Real.hasDerivAt_sqrt pos.ne'
    apply ((root.mul (transport y hy t ht)).sub ((hasDerivAt_const y d).div root
      (Real.sqrt_pos.mpr pos).ne')).congr_deriv
    field_simp [pos.ne',(Real.sqrt_pos.mpr pos).ne']
    ring_nf
    rw [show Real.sqrt y ^ 3 = y * Real.sqrt y by rw [pow_succ, Real.sq_sqrt pos.le]]
    ring
  have residual (t : ℝ) (ht : t∈Ioo u v) : HasDerivAt (R x) 0 t := by
    have dl (y : ℝ) := ((hasDerivAt_id' t).const_mul d).div_const y
    have df := ((vertical p hp t ht).sub (dl p)).const_mul (Real.sqrt p)
    apply (((vertical x hx t ht).sub (dl x)).sub (df.div_const (Real.sqrt x))).congr_deriv
    have eq := first t ht
    have frac (y : ℝ) (hy : 0 < y) : d/Real.sqrt y = Real.sqrt y*(d/y) := by
      field_simp [hy.ne',(Real.sqrt_pos.mpr hy).ne']; linear_combination -d * Real.sq_sqrt hy.le
    rw [frac x xs, frac p ps, ← mul_sub, ← mul_sub] at eq
    simp only [mul_one,sub_eq_zero]
    apply (eq_div_iff (Real.sqrt_pos.mpr xs).ne').mpr
    simpa [mul_comm] using eq
  have eq := null_interval_constant hq residual z hz
  dsimp only [R] at eq ⊢
  linarith

/-- The Lorentz characteristic identities give the positive product of the
diagonal covariant entries from two distinct real eigenvalues. Commutation
with the potential Hessian then yields (N3), including nonvanishing of U. -/
theorem null_commuting_curvature {m₁ m₂ h p U wxx wzz : ℝ} (distinct : m₁≠m₂)
    (trace : 2*h=m₁+m₂) (det : h^2-p*U=m₁*m₂) (comm : p*wzz=U*wxx) :
    0 < (m₁-m₂)^2/4 ∧ U≠0 ∧ p*U=(m₁-m₂)^2/4 ∧ U^2*wxx=(m₁-m₂)^2/4*wzz := by
  have pos : 0 < (m₁-m₂)^2/4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr distinct)) (by norm_num)
  have prod : p*U=(m₁-m₂)^2/4 := by rw [show h=(m₁+m₂)/2 by linarith] at det; nlinarith
  refine ⟨pos,fun hu => by simp [hu] at prod; linarith,prod,?_⟩
  rw [← prod]; linear_combination -U*comm

end
end Ericksen.OneTwist
