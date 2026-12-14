import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Trigonometric

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variation of constants on a unit log-time interval. The derivative is one-sided
at the initial endpoint. No differentiability of the ambient norm is used. -/
theorem growing_unit_interval {y v : ℝ → E} {M s : ℝ} (hs : 0≤s)
    (der : ∀ t∈Ici (0:ℝ), HasDerivWithinAt y (v t) (Ici 0) t)
    (err : ∀ t∈Ici (0:ℝ), ‖v t-y t‖≤M/4) :
    ‖Real.exp (-1) • y (s+1)-y s‖≤M/4 := by
  let w := fun t => Real.exp (s-t) • y t
  have wd (t : ℝ) (ht : t∈Icc s (s+1)) :
      HasDerivWithinAt w (Real.exp (s-t) • (v t-y t)) (Icc s (s+1)) t := by
    have hd := (((hasDerivAt_const t s).sub (hasDerivAt_id t)).exp.hasDerivWithinAt
      (s:=Icc s (s+1))).smul ((der t (hs.trans ht.1)).mono (fun _ hx => hs.trans hx.1))
    convert hd using 1
    simp [smul_sub]; module
  have h := norm_image_sub_le_of_norm_deriv_le_segment' wd (C:=M/4) (by
    intro t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.1))).trans
      (err t (hs.trans ht.1))) (s+1) (right_mem_Icc.mpr (by linarith))
  simpa [w,show s-(s+1)= -1 by ring] using h

/-- A bounded forward orbit in a growing direction, with relative velocity error
at most one quarter, vanishes at every nonnegative time. -/
theorem bounded_growing_half_orbit {y v : ℝ → E} {B : ℝ}
    (bd : ∀ t∈Ici (0:ℝ), ‖y t‖≤B)
    (der : ∀ t∈Ici (0:ℝ), HasDerivWithinAt y (v t) (Ici 0) t)
    (err : ∀ t∈Ici (0:ℝ), ‖v t-y t‖≤‖y t‖/4) :
    ∀ t∈Ici (0:ℝ), y t=0 := by
  let S := (fun t => ‖y t‖) '' Ici (0:ℝ)
  let M := sSup S
  have bounded : BddAbove S := ⟨B,by rintro _ ⟨t,ht,rfl⟩; exact bd t ht⟩
  have upper t (ht : 0≤t) : ‖y t‖≤M := le_csSup bounded ⟨t,ht,rfl⟩
  have nonneg : 0≤M := (norm_nonneg _).trans (upper 0 le_rfl)
  have small : M≤M/2+M/4 := by
    change sSup S ≤ _
    apply csSup_le (show S.Nonempty from ⟨_,(0:ℝ),Set.mem_Ici.mpr le_rfl,rfl⟩)
    rintro _ ⟨t,ht,rfl⟩
    have dist := growing_unit_interval (M:=M) ht der (fun u hu => (err u hu).trans (by linarith [upper u hu]))
    have h₁ := norm_sub_le (Real.exp (-1) • y (t+1)) (Real.exp (-1) • y (t+1)-y t)
    rw [sub_sub_cancel] at h₁
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h₁
    have ex : Real.exp (-1)≤1/2 := by rw [Real.exp_neg, ← one_div]; apply one_div_le_one_div_of_le (by norm_num); linarith [Real.add_one_le_exp (1:ℝ)]
    have h₂ := mul_le_mul ex (upper (t+1) (by linarith [show 0≤t from ht])) (norm_nonneg _) (by norm_num)
    linarith
  intro t ht
  apply norm_le_zero_iff.mp
  linarith [upper t ht]
end
end Ericksen.Plane.CylinderModes
