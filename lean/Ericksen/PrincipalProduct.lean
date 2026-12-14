import Ericksen.PrincipalTranslationTangent

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix OrbitPair

/-- Signed coefficient of a displacement along the chosen translation. -/
def height (u : V) : V →L[ℝ] ℝ := (dot u u)⁻¹ • axisForm u

/-- Projection of a displacement into the plane normal to the translation. -/
def foot (u : V) : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (height u).smulRight u

/-- The projected displacement lies in the transverse plane. -/
theorem foot_normal (u h : V) (nu : u≠0) : dot u (foot u h)=0 := by
  have nn : dot u u≠0 := fun z => nu (dotProduct_self_eq_zero.mp z)
  change dotProduct u (h-((dot u u)⁻¹*axisForm u h) • u)=0
  rw [dotProduct_sub,dotProduct_smul,axisForm_apply]
  change dot u h-((dot u u)⁻¹*dot u h)*dot u u=0
  field_simp

/-- A fixed principal matched translation gives a fixed physical axial coordinate on a whole germ. -/
theorem axial_coordinate (c : Chart) {u v : V} (nu : u≠0)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v)
    (pr : ∀ᶠ x in 𝓝 c.base.coords,principalSource c x u) :
    ∀ᶠ h in 𝓝 (0:V), dot v (placed c (c.base.coords+h)-placed c c.base.coords)=
      dot v v*height u h := by
  let o:=c.base.coords; let f:=placed c; let ψ:=translationShear f u v
  have reg : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ ψ x ∧ fderiv ℝ ψ x=0 := by
    filter_upwards [c.openSource.mem_nhds c.hasBase,push,pr] with x hx ax prin
    have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
    exact ⟨((axisForm v).differentiableAt.comp x df).sub ((axisForm u).differentiableAt.const_mul _),
      (shear_zero_iff_principal c hx nu ax).2 prin⟩
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp reg
  have tend : Tendsto (fun h : V => o+h) (𝓝 0) (𝓝 o) := by
    simpa using (continuous_const.add (continuous_id (X:=V))).continuousAt (x:=0) |>.tendsto
  filter_upwards [tend.eventually (Metric.ball_mem_nhds o hr)] with h hh
  have eq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball o r).isPreconnected
    (fun z hz => (ball hz).1.differentiableWithinAt) (fun z hz => (ball hz).2) hh (Metric.mem_ball_self hr)
  change axisForm v (f (o+h))-_ * axisForm u (o+h)=axisForm v (f o)-_*axisForm u o at eq
  rw [map_add] at eq
  change dotProduct v (_-_)=_ 
  rw [dotProduct_sub]
  change dot v (f (o+h))-dot v (f o)=dot v v*((dot u u)⁻¹*axisForm u h)
  simp only [axisForm_apply,div_eq_mul_inv] at eq ⊢
  linear_combination eq

private theorem abs_le_end {a t : ℝ} (ht : t∈uIcc 0 a) : |t|≤|a| := by
  rcases mem_uIcc.mp ht with ⟨hp,ha⟩ | ⟨ha,hp⟩
  · rwa [abs_of_nonneg hp,abs_of_nonneg (hp.trans ha)]
  · rw [abs_of_nonpos hp,abs_of_nonpos (ha.trans hp)]; linarith

/-- Integrate an actual matched translation from the base transverse plane on a single neighborhood. -/
theorem translate_from_plane (c : Chart) (u v : V)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v) :
    ∀ᶠ h in 𝓝 (0:V), placed c (c.base.coords+h)=
      placed c (c.base.coords+foot u h)+height u h • v := by
  let o:=c.base.coords; let f:=placed c
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (push.and (c.openSource.mem_nhds c.hasBase))
  have ct : Continuous (fun h : V => ‖foot u h‖+|height u h| *‖u‖) :=
    (foot u).continuous.norm.add ((height u).continuous.abs.mul continuous_const)
  have small := ct.continuousAt (x:=0) |>.tendsto.eventually (gt_mem_nhds (show ‖foot u 0‖+|height u 0| *‖u‖<r by simpa using hr))
  filter_upwards [small] with h hh
  have eq := matched_translation_segment f (x:=o+foot u h) (u:=u) (v:=v) (a:=height u h) (by
    intro t ht
    have ball : o+foot u h+t • u∈Metric.ball o r := by
      rw [Metric.mem_ball,dist_eq_norm,show o+foot u h+t • u-o=foot u h+t • u by abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right (abs_le_end ht) (norm_nonneg _)) _) hh
    have hz:=hball ball
    exact ⟨(c.smooth.contDiffAt (c.openSource.mem_nhds hz.2)).differentiableAt (by simp),hz.1⟩)
  rw [show o+foot u h+height u h • u=o+h by change o+(h-height u h • u)+height u h • u=o+h; abel] at eq
  exact eq

/-- The actual tangent is a transverse-plane map times the prescribed axial translation on a neighborhood of its mark. -/
theorem tangent_product {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    let c:=a.frame.chart; let o:=c.base.coords; let f:=placed c
    ∀ᶠ h in 𝓝 (0:V), dot v (f (o+foot u h)-f o)=0 ∧
      f (o+h)=f (o+foot u h)+height u h • v := by
  let c:=a.frame.chart
  have push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v := Filter.mem_of_superset (c.openSource.mem_nhds c.hasBase) a.forward_translation
  have ax:=axial_coordinate c nu push (tangent_principal_germ a nu)
  have tend : Tendsto (foot u) (𝓝 (0:V)) (𝓝 0) := by simpa using (foot u).continuous.continuousAt (x:=0) |>.tendsto
  filter_upwards [tend.eventually ax,translate_from_plane c u v push] with h eq trans
  refine ⟨eq.trans ?_,trans⟩
  change dot v v*((dot u u)⁻¹*axisForm u (foot u h))=0
  rw [axisForm_apply,foot_normal u h nu,mul_zero,mul_zero]

end
end Ericksen.Plane
