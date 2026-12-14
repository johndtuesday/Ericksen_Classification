import Ericksen.AffineRankOne
import Mathlib.Analysis.ODE.Gronwall

namespace Ericksen.Plane
noncomputable section
open Set

/-- Along an axial trajectory the discrepancy between the radial field
and the predicted affine multiple solves a homogeneous linear equation. -/
theorem axial_discrepancy_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (γ : ℝ → E) (a t : ℝ)
    (hr : DifferentiableAt ℝ R (γ t)) (hz : DifferentiableAt ℝ Z (γ t))
    (vel : HasDerivAt γ (Z (γ t)) t)
    (bracket : fderiv ℝ Z (γ t) (R (γ t))-fderiv ℝ R (γ t) (Z (γ t))=Z (γ t)) :
    HasDerivAt (fun s=>R (γ s)-(a-s) • Z (γ s))
      (fderiv ℝ Z (γ t) (R (γ t)-(a-t) • Z (γ t))) t := by
  have lhs:=hr.hasFDerivAt.comp_hasDerivAt t vel
  have rhs:=((hasDerivAt_id t).const_sub a).smul (hz.hasFDerivAt.comp_hasDerivAt t vel)
  convert lhs.sub rhs using 1
  simp only [map_sub,map_smul,Function.comp_apply,id_eq,neg_one_smul]
  rw [eq_add_of_sub_eq bracket]; abel

/-- A single dependent initial condition persists along the forward
trajectory, with coefficient a - t. The derivative of the axial field
need only be bounded along the trajectory. -/
theorem axial_affine_transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (γ : ℝ → E) (a C : ℝ)
    (hr : Differentiable ℝ R) (hz : Differentiable ℝ Z)
    (vel : ∀ t,0≤t → HasDerivAt γ (Z (γ t)) t)
    (bracket : ∀ t,0≤t → fderiv ℝ Z (γ t) (R (γ t))-fderiv ℝ R (γ t) (Z (γ t))=Z (γ t))
    (bound : ∀ t,0≤t → ‖fderiv ℝ Z (γ t)‖≤C)
    (initial : R (γ 0)=a • Z (γ 0)) : ∀ t,0≤t → R (γ t)=(a-t) • Z (γ t) := by
  let h:=fun t=>R (γ t)-(a-t) • Z (γ t)
  have dh (t : ℝ) (ht : 0≤t) : HasDerivAt h (fderiv ℝ Z (γ t) (h t)) t :=
    axial_discrepancy_derivative R Z γ a t (hr _) (hz _) (vel t ht) (bracket t ht)
  intro t ht
  have zero : h 0=0 := by simp [h,initial]
  have estimate (s : ℝ) (hs : 0≤s) : ‖fderiv ℝ Z (γ s) (h s)‖≤C*‖h s‖+0 := by
    rw [add_zero]
    exact ((fderiv ℝ Z (γ s)).le_opNorm (h s)).trans
      (mul_le_mul_of_nonneg_right (bound s hs) (norm_nonneg _))
  have est:=norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=t) (δ:=0) (K:=C) (ε:=0)
    (fun s hs=>(dh s hs.1).continuousAt.continuousWithinAt)
    (fun s hs=>(dh s hs.1).hasDerivWithinAt) (by rw [zero,norm_zero])
    (fun s hs=>estimate s hs.1) t ⟨ht,le_rfl⟩
  have vanish : ‖h t‖≤0 := by simpa [gronwallBound] using est
  exact sub_eq_zero.mp (norm_le_zero_iff.mp vanish)

/-- If one complete forward axial trajectory starts at a rank drop and
stays in a compact set, the axial field has a zero somewhere in that set.
No rank condition is imposed at other points. -/
theorem compact_axial_zero_of_rank_drop {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (R Z : E → E) (γ : ℝ → E) (compact : IsCompact K)
    (hr : Differentiable ℝ R) (hz : ContDiff ℝ 1 Z)
    (inside : ∀ t,0≤t → γ t∈K) (vel : ∀ t,0≤t → HasDerivAt γ (Z (γ t)) t)
    (bracket : ∀ x∈K,fderiv ℝ Z x (R x)-fderiv ℝ R x (Z x)=Z x)
    (dep : ¬LinearIndependent ℝ ![Z (γ 0),R (γ 0)]) : ∃ x∈K,Z x=0 := by
  by_contra! nz
  have base:=inside 0 le_rfl
  have nonempty : K.Nonempty:=⟨_,base⟩
  rw [LinearIndependent.pair_iff' (nz _ base)] at dep
  push_neg at dep
  obtain ⟨a,initial⟩:=dep
  have zd:=hz.differentiable (by norm_num)
  obtain ⟨b,_,derivMax⟩:=compact.exists_isMaxOn nonempty
    ((hz.continuous_fderiv (by norm_num)).norm.continuousOn)
  obtain ⟨c,_,radialMax⟩:=compact.exists_isMaxOn nonempty hr.continuous.norm.continuousOn
  obtain ⟨z,hzK,axialMin⟩:=compact.exists_isMinOn nonempty hz.continuous.norm.continuousOn
  have drift:=axial_affine_transport R Z γ a _ hr zd vel (fun t h=>bracket _ (inside t h))
    (fun t h=>derivMax (inside t h)) initial.symm
  have pos : 0<‖Z z‖:=norm_pos_iff.mpr (nz _ hzK)
  obtain ⟨t,large⟩:=exists_gt (max 0 (a+‖R c‖/‖Z z‖))
  have ht:=lt_of_le_of_lt (le_max_left ..) large
  have size:=lt_of_le_of_lt (le_max_right ..) large
  have gap : ‖R c‖/‖Z z‖<t-a := by linarith
  have later : 0≤t-a := (div_nonneg (norm_nonneg _) pos.le).trans gap.le
  have small:=(div_lt_iff₀ pos).mp gap
  have cmp : ‖R (γ t)‖≤‖R c‖ := radialMax (inside t ht.le)
  rw [drift t ht.le,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith : a-t≤0)] at cmp
  have low : (t-a)*‖Z z‖≤(t-a)*‖Z (γ t)‖ :=
    mul_le_mul_of_nonneg_left (axialMin (inside t ht.le)) later
  linarith

end
end Ericksen.Plane
