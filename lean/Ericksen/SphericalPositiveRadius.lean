import Ericksen.SphericalJacobianVolume
import Ericksen.SphereChart
import Ericksen.SphericalNormLaplacian

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The Cartesian radius is positive away from zero and its square is the
measured Euclidean quadratic form. -/
theorem radial_length_square (v : V) :
    0≤normRadius v ∧ normRadius v^2=dot v v ∧ (v≠0 → 0<normRadius v) := by
  have nn : 0≤dot v v:=Finset.sum_nonneg fun i _=>mul_self_nonneg (v i)
  exact ⟨Real.sqrt_nonneg _,Real.sq_sqrt nn,fun nz=>Real.sqrt_pos.mpr (lt_of_le_of_ne nn (Ne.symm fun h=>nz (dotProduct_self_eq_zero.mp h)))⟩

/-- Normalize the sign of the radial multiplier in the inverse spherical
formula. A single orthogonal matrix absorbs the sign on the whole neighborhood,
and its determinant is the sign in the cubic radius equation. -/
theorem spherical_positive_inverse {f : V→V} {C D z : V} {Q : Mat} {a : ℝ→ℝ} {B : ℝ}
    (off : z≠C) (orth : Q.transpose*Q=1) (det : Q.det=1)
    (sa : ContinuousAt a (dot (z-C) (z-C)))
    (form : ∀ᶠ y in 𝓝 z,let t:=dot (y-C) (y-C);a t≠0 ∧ f y=D+a t • Q.mulVec (y-C))
    (cube : ∀ᶠ y in 𝓝 z,let t:=dot (y-C) (y-C);(a t*Real.sqrt t)^3=(Real.sqrt t)^3+B) :
    ∃ M : Mat,M.transpose*M=1 ∧ (M.det=1 ∨ M.det= -1) ∧ ∀ᶠ y in 𝓝 z,
      let r:=normRadius (y-C);let R:=normRadius (f y-D)
      0<r ∧ 0<R ∧ R^3=M.det*(r^3+B) ∧ f y-D=(R/r) • M.mulVec (y-C) := by
  let t:=fun y:V=>dot (y-C) (y-C)
  have ct : ContinuousAt (a ∘ t) z := ContinuousAt.comp (f:=t) (g:=a) sa ((spherical_squared_radius C).1.continuous.continuousAt)
  have common (s : ℝ) (hs : s=1 ∨ s= -1) (sign : ∀ᶠ y in 𝓝 z,0<s*a (t y)) :
      let M:=s • Q
      M.transpose*M=1 ∧ (M.det=1 ∨ M.det= -1) ∧ ∀ᶠ y in 𝓝 z,
      let r:=normRadius (y-C);let R:=normRadius (f y-D)
      0<r ∧ 0<R ∧ R^3=M.det*(r^3+B) ∧ f y-D=(R/r) • M.mulVec (y-C) := by
    let M:=s • Q
    have ss : s*s=1:=by rcases hs with rfl|rfl <;> norm_num
    have od : M.transpose*M=1 := by rcases hs with rfl|rfl <;> simp [M,orth]
    have md : M.det=s := by rcases hs with rfl|rfl <;> norm_num [M,det,Matrix.det_neg,Fin.sum_univ_three]
    refine ⟨od,by change M.det=1 ∨ M.det= -1;rw [md];exact hs,?_⟩
    filter_upwards [form,cube,sign,continuousAt_id.eventually_ne off] with y pair cp pos away
    let v:=y-C;let r:=normRadius v;let R:=normRadius (f y-D)
    have pr : 0<r:=(radial_length_square v).2.2 (sub_ne_zero.mpr away)
    have raw : f y-D=a (t y) • Q.mulVec v:=by rw [pair.2];abel
    have qt : dot (Q.mulVec v) (Q.mulVec v)=dot v v:=motion_column_pair (⟨Q,orth,0⟩ : Motion) v v
    have sq : R^2=(s*a (t y)*r)^2:=by
      rw [show R^2=_ from (radial_length_square _).2.1,raw]
      change dotProduct _ _=_
      rw [smul_dotProduct,dotProduct_smul,show dotProduct (Q.mulVec v) (Q.mulVec v)=_ from qt]
      simp only [smul_eq_mul];rw [mul_pow,mul_pow,show s^2=1 by simpa [sq] using ss,(radial_length_square v).2.1];ring
    have eqR : R=s*a (t y)*r := (pow_left_inj₀ (radial_length_square _).1 (mul_pos pos pr).le (by decide : 2≠0)).mp sq
    have ratio : R/r=s*a (t y):=(div_eq_iff pr.ne').mpr eqR
    refine ⟨pr,by change 0<R;rw [eqR];exact mul_pos pos pr,?_,?_⟩
    · change R^3=M.det*(r^3+B)
      change (a (t y)*r)^3=r^3+B at cp
      rw [md,eqR,←cp];rcases hs with rfl|rfl <;> ring
    · change f y-D=(R/r) • M.mulVec v
      rw [ratio,raw,show M=s • Q from rfl,smul_mulVec_assoc,smul_smul,show s*a (t y)*s=a (t y) by linear_combination a (t y)*ss]
  rcases lt_or_gt_of_ne form.self_of_nhds.1 with neg|pos
  · refine ⟨(-1:ℝ) • Q,common (-1) (Or.inr rfl) ?_⟩
    exact (ct.eventually_lt continuousAt_const neg).mono fun y h=>by change a (t y)<0 at h;linarith
  · refine ⟨(1:ℝ) • Q,common 1 (Or.inl rfl) ?_⟩
    exact (continuousAt_const.eventually_lt ct pos).mono fun y h=>by simpa only [one_mul] using h

/-- At corresponding positive radii the signed inverse cube law inverts to
the exact real cube-root convention used in the project's Family 4. -/
theorem spherical_forward_radius {e r R B : ℝ} (sign : e=1 ∨ e= -1) (pr : 0<r)
    (cube : R^3=e*(r^3+B)) : 0<e*R^3-B ∧ F4.radius e (-B) R=r := by
  have eq : e*R^3-B=r^3:=by rw [cube];rcases sign with rfl|rfl <;> ring
  have pos : 0<e*R^3-B:=eq.symm ▸ pow_pos pr 3
  refine ⟨pos,?_⟩
  apply (show Odd 3 by decide : Odd 3).pow_injective (R:=ℝ)
  exact (F4.root3_cube (show 0≤e*R^3+ -B from pos.le)).trans eq
end
end Ericksen.Variable
