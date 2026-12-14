import Ericksen.InwardFreeRayCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- One negative integer radial weight. Multiplying by radius to the opposite
power eliminates the linear term. Uniform forcing then bounds the component
without any differentiability assumption at radius zero. -/
theorem inward_negative_mode_bound (m : ℕ) {y v : ℝ → E} {δ B : ℝ}
    (limit : Tendsto y (𝓝[>] 0) (𝓝 0))
    (ode : ∀ t∈Ioo 0 δ,HasDerivAt y (t⁻¹ • v t) t)
    (err : ∀ t∈Ioo 0 δ,‖v t+((m+1:ℕ):ℝ) • y t‖≤B) {r : ℝ} (hr : r∈Ioo 0 δ) : ‖y r‖≤B := by
  let f := fun t : ℝ => t^(m+1) • y t
  have df (t : ℝ) (ht : t∈Ioo 0 δ) :
      HasDerivAt f (t^m • (v t+((m+1:ℕ):ℝ) • y t)) t := by
    convert ((hasDerivAt_pow (m+1) t).smul (ode t ht)) using 1
    simp only [Nat.add_sub_cancel,smul_add,smul_smul,pow_succ,mul_assoc,mul_inv_cancel₀ ht.1.ne',mul_one]
    module
  have vanish : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [f,smul_zero] using (((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).pow (m+1)).smul limit
  have bound : ∀ᶠ s in 𝓝[>] (0:ℝ),‖f r-f s‖≤r^m*B*(r-s) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.1)] with s hs sr
    have inside {t} (ht : t∈Icc s r) : t∈Ioo 0 δ := ⟨lt_of_lt_of_le hs ht.1,ht.2.trans_lt hr.2⟩
    have h := (convex_Icc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (df t (inside ht)).hasDerivWithinAt) (C:=r^m*B) (fun t ht => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inside ht).1.le _)]
        exact mul_le_mul (pow_le_pow_left₀ (inside ht).1.le ht.2 _) (err t (inside ht)) (norm_nonneg _) (pow_nonneg hr.1.le _))
      (left_mem_Icc.mpr sr.le) (right_mem_Icc.mpr sr.le)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr sr.le)] using h
  have left := (tendsto_const_nhds (x:=f r) |>.sub vanish).norm
  have right := (tendsto_const_nhds (x:=r^m*B)).mul
    (tendsto_const_nhds (x:=r) |>.sub ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))))
  have h := le_of_tendsto_of_tendsto left right bound
  simp only [sub_zero,f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.1.le _)] at h
  apply le_of_mul_le_mul_left (a:=r^(m+1)) _ (pow_pos hr.1 _)
  calc
    _ ≤ _ := h
    _ = _ := by rw [pow_succ]; ring

/-- The two negative transverse modes must vanish along a convergent inward ray.
The error is small relative to their joint displacement in the product norm. -/
theorem inward_transverse_vanish {y v : ℝ → X×Y} {δ : ℝ} (limit : Tendsto y (𝓝[>] 0) (𝓝 0))
    (bd : ∀ t∈Ioo 0 δ,‖y t‖≤1) (ode : ∀ t∈Ioo 0 δ,HasDerivAt y (t⁻¹ • v t) t)
    (err : ∀ t∈Ioo 0 δ,‖v t-(-(y t).1,(-2:ℝ) • (y t).2)‖≤(1/4:ℝ)*‖y t‖) :
    ∀ t∈Ioo 0 δ,y t=0 := by
  let S := (fun t => ‖y t‖) '' Ioo 0 δ
  have bounded : BddAbove S := ⟨1,by rintro _ ⟨t,ht,rfl⟩; exact bd t ht⟩
  let M := sSup S
  have upper (t) (ht : t∈Ioo 0 δ) : ‖y t‖≤M := le_csSup bounded ⟨t,ht,rfl⟩
  intro r hr
  have mp : 0≤M := (norm_nonneg _).trans (upper r hr)
  have eps (t) (ht : t∈Ioo 0 δ) := (err t ht).trans (mul_le_mul_of_nonneg_left (upper t ht) (by norm_num))
  have small : M≤1/4*M := by
    apply csSup_le (show S.Nonempty from ⟨_,r,hr,rfl⟩)
    rintro _ ⟨t,ht,rfl⟩
    change max ‖(y t).1‖ ‖(y t).2‖≤_
    apply max_le
    · apply inward_negative_mode_bound 0 (v:=fun u => (v u).1) ((continuous_fst.tendsto (0:X×Y)).comp limit) _ _ ht
      · intro u hu
        exact (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt u (ode u hu)
      · intro u hu
        have h := (le_max_left _ _).trans (eps u hu)
        simpa only [Prod.norm_def,Prod.fst_sub,sub_neg_eq_add,Nat.zero_add,Nat.cast_one,one_smul] using h
    · apply inward_negative_mode_bound 1 (v:=fun u => (v u).2) ((continuous_snd.tendsto (0:X×Y)).comp limit) _ _ ht
      · intro u hu
        exact (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt u (ode u hu)
      · intro u hu
        have h := (le_max_right _ _).trans (eps u hu)
        simpa only [Prod.norm_def,Prod.snd_sub,neg_smul,sub_neg_eq_add,Nat.cast_ofNat] using h
  apply norm_le_zero_iff.mp
  linarith [upper r hr]

end
end Ericksen.Plane.CylinderModes
