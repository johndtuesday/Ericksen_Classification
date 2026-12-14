import Ericksen.PhysicalNullBoundary
namespace Ericksen.OneTwist
noncomputable section
open Set Filter
open scoped Topology

/-- A nonzero second derivative excludes any nontrivial real affine relation
among the profile, the constant, and the coordinate even as germs at one point. -/
theorem real_affine_germ_independent {F : ℝ → ℝ} {z a b c : ℝ}
    (curv : deriv (deriv F) z ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, a * F t + b + c * t = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases ha : a = 0
  · subst a
    have eq : (fun t : ℝ => b + c*t) =ᶠ[𝓝 z] (fun _ => 0) := by simpa using h
    have d := eq.deriv_eq
    have hd := ((hasDerivAt_const z b).add ((hasDerivAt_id z).const_mul c)).deriv
    have hc : c = 0 := by simpa using hd.symm.trans d
    exact ⟨rfl, by simpa [hc] using eq.self_of_nhds, hc⟩
  · have eq : F =ᶠ[𝓝 z] (fun t => -(b+c*t)/a) := by
      filter_upwards [h] with t ht
      apply (eq_div_iff ha).mpr; linarith [mul_comm a (F t)]
    have ed := eq.deriv.deriv_eq
    have hd : deriv (fun t : ℝ => -(b+c*t)/a) = fun _ => -c/a := by
      funext t
      simpa using ((((hasDerivAt_const t b).add ((hasDerivAt_id t).const_mul c)).neg).div_const a).deriv
    rw [hd, deriv_const] at ed
    exact (curv ed).elim

/-- A complex affine relation on an open subinterval is trivial when the real
profile has nonzero second derivative there. The scalar coefficients may be complex. -/
theorem complex_affine_germ_independent {F : ℝ → ℝ} {z : ℝ} {a b c : ℂ}
    (curv : deriv (deriv F) z ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, a * (F t : ℂ) + b + c * (t : ℂ) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hr := real_affine_germ_independent (a := a.re) (b := b.re) (c := c.re) curv
    (by filter_upwards [h] with t ht; simpa [Complex.mul_re] using congrArg Complex.re ht)
  have hi := real_affine_germ_independent (a := a.im) (b := b.im) (c := c.im) curv
    (by filter_upwards [h] with t ht; simpa [Complex.mul_im] using congrArg Complex.im ht)
  exact ⟨Complex.ext hr.1 hi.1, Complex.ext hr.2.1 hi.2.1, Complex.ext hr.2.2 hi.2.2⟩

/-- Multiplication by a nonzero continuous complex function on an open real
interval cannot annihilate a nontrivial affine combination of a curved profile. -/
theorem continuous_affine_product_regular {u v : ℝ} {F : ℝ → ℝ}
    (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0)
    {f : Ioo u v → ℂ} (cont : Continuous f) {p : Ioo u v} (hp : f p ≠ 0)
    {a b c : ℂ} (zero : ∀ z : Ioo u v, f z * (a * (F z : ℂ) + b + c * (z.val : ℂ)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  apply complex_affine_germ_independent (curv p p.property)
  have he : ∀ᶠ (z : Ioo u v) in 𝓝 p, a * (F z : ℂ) + b + c * (z.val : ℂ) = 0 := by
    filter_upwards [cont.continuousAt.eventually_ne hp] with z hz
    exact (mul_eq_zero.mp (zero z)).resolve_left hz
  have hh : ∀ᶠ t in 𝓝[ Ioo u v ] p.val, a * (F t : ℂ) + b + c * (t : ℂ) = 0 := by
    rw [← map_nhds_subtype_val p]; exact he
  rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds p.property)] at hh

end
end Ericksen.OneTwist
