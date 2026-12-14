import Ericksen.MeridianMetricCompletion

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Matrix

private theorem len_zero {p : P} (h : meridianLengthSq p=0) : p=0 := by
  unfold meridianLengthSq at h
  ext i; fin_cases i
  · exact sq_eq_zero_iff.mp (show (p 0)^2=0 by linarith only [sq_nonneg (p 0),sq_nonneg (p 1),h])
  · exact sq_eq_zero_iff.mp (show (p 1)^2=0 by linarith only [sq_nonneg (p 0),sq_nonneg (p 1),h])

private theorem latitude_smul (v : P) {t : ℝ} (h : 0<t) :
    (t • v) 1/Real.sqrt (meridianLengthSq (t • v))=v 1/Real.sqrt (meridianLengthSq v) := by
  have len : meridianLengthSq (t • v)=t^2*meridianLengthSq v := by simp [meridianLengthSq]; ring
  rw [len,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le]
  change t*v 1/(t*_) = _
  exact mul_div_mul_left _ _ h.ne'

/-- Homogeneity and strict angular ordering imply injectivity even on
the two axes, provided that no noncentral point collapses to the center. -/
theorem meridian_injective_of_angular_order (G : P → P) (center : G 0=0)
    (regular : ∀ p : P,0≤p 0 → G p=0 → p=0)
    (hom : ∀ p : P,0≤p 0 → ∀ t : ℝ,0<t → G (t • p)=t • G p)
    (mono : StrictMonoOn (meridianLatitude G) (Icc (-1:ℝ) 1)) : InjOn G {p | 0≤p 0} := by
  intro p hp q hq eq
  by_cases a : p=0
  · rw [a,center] at eq
    exact a.trans (regular q hq eq.symm).symm
  by_cases b : q=0
  · rw [b,center] at eq
    exact (regular p hp eq).trans b.symm
  obtain ⟨s,hs,u,hu,ep⟩ := unit_meridian_ray hp a
  obtain ⟨t,ht,v,hv,eq'⟩ := unit_meridian_ray hq b
  have rad (l : ℝ) : 0≤unitMeridian l 0 := Real.sqrt_nonneg _
  rw [ep,eq',hom _ (rad _) _ hs,hom _ (rad _) _ ht] at eq
  have angle := congrArg (fun x : P => x 1/Real.sqrt (meridianLengthSq x)) eq
  dsimp only at angle
  rw [latitude_smul _ hs,latitude_smul _ ht] at angle
  have uv := mono.injOn hu hv (show meridianLatitude G u=meridianLatitude G v from angle)
  subst v
  have ne : G (unitMeridian u)≠0 := by
    intro h; apply a; rw [ep,regular _ (rad _) h,smul_zero]
  have st : s=t := (smul_left_injective ℝ ne) eq
  rw [ep,eq',st]

/-- On the whole open meridian, local physical realizations alone force
both scale factors. Continuity, axis correspondence and injectivity of
a completed quotient are consequences of the physical hypotheses. -/
theorem open_realized_meridian_scales {d : V} (G : P → P) (k : ℝ) (hk : 0<k)
    (marks : ∀ p : P,0<p 0 → Nonempty (RealizedMeridianMark d G k p)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0<p 0 → G p=![Real.sqrt α*p 0,p 1/(k*α)] := by
  obtain ⟨H,L,agree,bounds⟩ := realized_meridian_completion marks
  let U := {p : P | 0<p 0}
  have op : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hm (p : P) (hp : 0<p 0) : Nonempty (RealizedMeridianMark d H k p) := by
    let m := (marks p hp).some
    have germ : G =ᶠ[𝓝 p] H := by
      filter_upwards [op.mem_nhds (show p∈U from hp)] with z hz; exact agree hz
    exact ⟨{m with agreement:=germ.symm.trans m.agreement}⟩
  have ct := L.continuous
  have hom := meridian_euler_homogeneity H ct.continuousOn (fun p hp => realized_meridian_euler (hm p hp).some)
  have center : H 0=0 := by
    have b := (bounds 0 (le_refl (0:ℝ))).1
    simp [meridianLengthSq] at b
    exact len_zero (le_antisymm b (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have reg (p : P) (hp : 0≤p 0) (h : H p=0) : p=0 := by
    have b := (bounds p hp).2.1; rw [h] at b
    simp [meridianLengthSq] at b
    exact len_zero (le_antisymm b (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have axis (z : ℝ) : H ![0,z] 0=0 := by
    have b := (bounds ![0,z] (le_refl (0:ℝ))).2.2.2
    simp only [cons_val_zero,zero_pow (by decide : 2≠0),mul_zero] at b
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))).resolve_right hk.ne'
  have path : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  have coord (i : Fin 2) : Continuous (fun u => H (unitMeridian u) i) := (continuous_apply i).comp (ct.comp path)
  have N : Continuous (meridianNormProfile H) := ((coord 0).pow 2).add ((coord 1).pow 2)
  have pos (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : 0<meridianNormProfile H u := by
    have nn : 0≤meridianNormProfile H u := add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine lt_of_le_of_ne nn fun h => ?_
    have zero := reg _ (Real.sqrt_nonneg _) (len_zero h.symm)
    have v : u=0 := congrFun zero 1
    have r := congrFun zero 0
    simp [unitMeridian,v] at r
  have cy := (coord 1).continuousOn.div N.sqrt.continuousOn (fun u hu => (Real.sqrt_pos.mpr (pos u hu)).ne')
  have incr (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) : 0<deriv (meridianLatitude H) u := by
    have radial : 0<unitMeridian u 0 := Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith only [hu.1])])
    let m := (hm _ radial).some
    obtain ⟨v,vr,vt,val⟩ := off_axis_spherical_parameters _ m.offAxis
    obtain ⟨dn,dy,positive,ht,⟨chart⟩⟩ := physical_mark_produces_chart (realized_angular_mark m v vr vt val).some hu
    have vol := (physical_angular_equations chart hu ht positive dn (dy.differentiableAt (by norm_num))).2
    rw [vol.deriv]; exact one_div_pos.mpr (mul_pos hk (pow_pos (Real.sqrt_pos.mpr positive) 3))
  have mono : StrictMonoOn (meridianLatitude H) (Icc (-1:ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _) cy
    (fun u hu => incr u (by rwa [interior_Icc] at hu))
  obtain ⟨α,ha,form⟩ := realized_meridian_scales H k hk ct.continuousOn
    (meridian_injective_of_angular_order H center reg hom mono) center (fun p hp => (bounds p hp).2.2.1) axis hm
  exact ⟨α,ha,fun p hp => (agree hp).trans (form p hp.le)⟩

end
end Ericksen.Plane
