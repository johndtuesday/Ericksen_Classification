import Ericksen.SeparatedLapseFactors
namespace Ericksen.OneTwist
open Filter Topology
noncomputable section

/-- A positive length on a fixed leaf cannot satisfy both reduced ODEs
in D.2. The constants α>0 and β≥0 absorb the fixed nonzero shear weights
and constant transverse length. The coefficient c may have either sign. -/
theorem frozen_leaf_ode_incompatible {B : ℝ → ℝ} {x c α β : ℝ} (positive : 0<B x)
    (hc : c≠0) (ha : 0<α) (hb : 0≤β) (db : DifferentiableAt ℝ B x)
    (ddb : DifferentiableAt ℝ (deriv B) x)
    (energy : ∀ᶠ y in 𝓝 x,deriv B y^2=c*(3*α*B y^2+β/B y^2))
    (acc : deriv (deriv B) x=c*(α*B x-β/B x^3)) : False := by
  let r:=B x
  have hr : r≠0:=positive.ne'
  have drive : 0<3*α*r^2+β/r^2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero hr)) (div_nonneg hb (sq_nonneg _))
  have speed : deriv B x≠0 := by
    intro hz
    have atx:=energy.self_of_nhds
    rw [hz,zero_pow (by decide : 2≠0)] at atx
    exact (mul_ne_zero hc drive.ne') atx.symm
  have law : HasDerivAt (fun s : ℝ=>c*(3*α*s^2+β/s^2)) (c*(6*α*r-2*β/r^3)) r := by
    convert ((((hasDerivAt_pow 2 r).const_mul (3*α)).add
      ((hasDerivAt_const r β).div (hasDerivAt_pow 2 r) (pow_ne_zero _ hr))).const_mul c) using 1
    simp
    field_simp [hr]
    ring_nf
    simp
  have eq:=(ddb.hasDerivAt.pow 2).unique ((law.comp x db.hasDerivAt).congr_of_eventuallyEq energy)
  change 2*(deriv B x)^(2-1)*deriv (deriv B) x=c*(6*α*r-2*β/r^3)*deriv B x at eq
  rw [acc] at eq
  change 2*(deriv B x)^(2-1)*(c*(α*r-β/r^3))=c*(6*α*r-2*β/r^3)*deriv B x at eq
  have cancel : (4*c*α*r)*deriv B x=0 := by linear_combination -eq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) ha.ne') hr) speed) cancel
end
end Ericksen.OneTwist
