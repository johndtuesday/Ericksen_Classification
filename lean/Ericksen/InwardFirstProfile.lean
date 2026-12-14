import Ericksen.InwardScalarCoefficients

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first radial derivative of a joint analytic extension is an analytic
axial profile. A single constant bounds the quadratic remainder on a fixed interval. -/
theorem inward_uniform_first_profile [CompleteSpace E] {P : ℝ×ℝ → E} (an : AnalyticAt ℝ P 0) {o : E}
    (edge : ∀ w,P (0,w)=o) :
    let V := fun w : ℝ => fderiv ℝ P (0,w) (1,0)
    ∃ δ K : ℝ,0<δ ∧ 0≤K ∧ AnalyticOnNhd ℝ V (Ioo (-δ) δ) ∧
      (∀ w∈Ioo (-δ) δ,HasDerivAt (fun r => P (r,w)) (V w) 0) ∧
      ∀ r∈Ioo 0 δ,∀ w∈Ioo (-δ) δ,‖P (r,w)-o-r • V w‖≤K*r^2 := by
  intro V
  let T := fun q : ℝ×ℝ => fderiv ℝ P q (1,0)
  have aT : AnalyticAt ℝ T 0 := ((ContinuousLinearMap.apply ℝ E ((1,0):ℝ×ℝ)).analyticAt _).comp an.fderiv
  obtain ⟨K,U,nh,lip⟩ := aT.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem nh (an.eventually_analyticAt.and aT.eventually_analyticAt))
  have box {t w : ℝ} (ht : |t|<δ) (hw : w∈Ioo (-δ) δ) : (t,w)∈ball (0:ℝ×ℝ) δ := by
    change max (dist t 0) (dist w 0)<δ
    simpa only [Real.dist_eq,sub_zero] using max_lt ht (abs_lt.mpr hw)
  have radial {t w : ℝ} (ht : |t|<δ) (hw : w∈Ioo (-δ) δ) :
      HasDerivAt (fun x => P (x,w)) (T (t,w)) t :=
    (inside (box ht hw)).2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  have zero : |(0:ℝ)|<δ := by simpa using dp
  refine ⟨δ,K,dp,K.coe_nonneg,fun w hw => (inside (box zero hw)).2.2.comp (f:=fun x : ℝ => (0,x))
    (analyticAt_const.prod analyticAt_id),fun w hw => radial zero hw,?_⟩
  intro r hr w hw
  let f := fun t : ℝ => P (t,w)-t • V w
  have small {t : ℝ} (ht : t∈Icc 0 r) : |t|<δ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hr.2
  have d (t) (ht : t∈Icc 0 r) : HasDerivWithinAt f (T (t,w)-V w) (Icc 0 r) t :=
    ((radial (small ht) hw).sub (by simpa using (hasDerivAt_id t).smul_const (V w))).hasDerivWithinAt
  have bound (t) (ht : t∈Icc 0 r) : ‖T (t,w)-V w‖≤(K:ℝ)*r := by
    have h := lip.dist_le_mul (t,w) (inside (box (small ht) hw)).1 (0,w) (inside (box zero hw)).1
    rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg ht.1,max_eq_left ht.1,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
  have h := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le d bound
    (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le)
  simpa only [f,edge,zero_smul,sub_zero,Real.norm_eq_abs,abs_of_pos hr.1,pow_two,mul_assoc,
    sub_right_comm (P (r,w)) (r • V w) o] using h

/-- A continuous profile nonzero at the central label gives a uniform positive
lower linear bound on a smaller fixed interval when the remainder is uniformly quadratic. -/
theorem inward_profile_lower {z : ℝ → ℝ → E} {j : ℝ} {o : E} {V : ℝ → E}
    (cont : ContinuousAt V 0) (nz : V 0≠0) {δ K : ℝ} (dp : 0<δ)
    (tail : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,‖z (j+w) r-o-r • V w‖≤K*r^2) :
    ∃ η c : ℝ,0<η ∧ η≤δ ∧ 0<c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,c*r≤dist (z (j+w) r) o := by
  let c := ‖V 0‖/4
  have cp : 0<c := div_pos (norm_pos_iff.mpr nz) (by norm_num)
  have near := cont.norm.tendsto.eventually (lt_mem_nhds (show 2*c<‖V 0‖ by dsimp [c]; linarith [norm_pos_iff.mpr nz]))
  obtain ⟨b,bp,inb⟩ := Metric.mem_nhds_iff.mp near
  have lim : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).const_mul K).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine ⟨min b δ,c,lt_min bp dp,min_le_right _ _,cp,?_⟩
  filter_upwards [tail,lim.eventually (gt_mem_nhds cp),self_mem_nhdsWithin] with r bd small hr w hw
  have inδ := (abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_right b δ)))
  have high : 2*c<‖V w‖ := inb (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
    ((abs_lt.mpr hw).trans_le (min_le_left b δ)))
  have pr : 0<r := hr
  have triangle : ‖r • V w‖≤‖z (j+w) r-o‖+‖z (j+w) r-o-r • V w‖ := by
    calc
      _ = ‖(z (j+w) r-o)-(z (j+w) r-o-r • V w)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pr] at triangle
  rw [dist_eq_norm]
  have error := bd w inδ
  have e : K*r^2≤c*r := by rw [pow_two,←mul_assoc]; exact mul_le_mul_of_nonneg_right small.le pr.le
  nlinarith [mul_lt_mul_of_pos_left high pr]

end
end Ericksen.Plane.CylinderModes
