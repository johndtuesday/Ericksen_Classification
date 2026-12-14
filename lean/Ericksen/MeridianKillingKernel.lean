import Ericksen.MeridianRebasing
import Mathlib.Analysis.Calculus.VectorField

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility
open scoped ContDiff

/-- Preservation of the actual principal directions holds as a germ on the
target, obtained by moving the mark of the same chart and frame. -/
theorem matched_chart_bracket_germ {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    ∀ᶠ z in 𝓝 f.point,∀ j,bracket (eigenFrame d f.axes j) t.field z = 0 := by
  let c := f.chart
  have mem := c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←base]; exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  filter_upwards [lim.eventually (based_meridian_rebase f),lim.eventually (eventually_eventually_nhds.mpr push),
    c.openTarget.mem_nhds mem] with z available ps inside
  obtain ⟨_,g,eq,axes⟩ := available
  have p : g.point=z := by rw [BasedFrame.point,eq]; exact congrArg Current.coords (c.rightInv _ inside)
  have gp : ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x) := by
    rw [eq]; exact ps
  intro j
  simpa only [axes,p] using matched_chart_frame_bracket g s t pos inj gp j

/-- Two fields commuting locally with a smooth rigid motion have a
commuting bracket at the mark, by the differential Jacobi identity. -/
theorem rigid_bracket_of_preserved_fields (t : Generator 0) (E F : V → V) (x : V)
    (he : ContDiffAt ℝ 2 E x) (hf : ContDiffAt ℝ 2 F x)
    (pe : bracket E t.field =ᶠ[𝓝 x] 0) (pf : bracket F t.field =ᶠ[𝓝 x] 0) :
    bracket t.field (bracket E F) x = 0 := by
  have sm : ContDiffAt ℝ 2 t.field x := by
    change ContDiffAt ℝ 2 (fun v : V => (0:ℝ) • v + t.rotation v + t.translation) x
    simpa only [zero_smul,zero_add] using (t.rotation.contDiff.add (contDiff_const (c:=t.translation))).contDiffAt
  have flip (A : V → V) (p : bracket A t.field =ᶠ[𝓝 x] 0) : bracket t.field A =ᶠ[𝓝 x] 0 :=
    p.mono fun z h => by change _ - _ = 0; exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  have ea := flip E pe
  have fa := flip F pf
  have jac := VectorField.leibniz_identity_lieBracket (by norm_num [minSmoothness] : minSmoothness ℝ 2 ≤ 2) sm he hf
  change bracket t.field (bracket E F) x = bracket (bracket t.field E) F x + bracket E (bracket t.field F) x at jac
  rw [jac]
  change fderiv ℝ F x (bracket t.field E x) - fderiv ℝ (bracket t.field E) x (F x) +
    (fderiv ℝ (bracket t.field F) x (E x) - fderiv ℝ E x (bracket t.field F x)) = 0
  rw [ea.self_of_nhds,fa.self_of_nhds,ea.fderiv_eq,fa.fderiv_eq]; simp

/-- Euclidean scalar products of two preserved vector fields are constant
to first order along the rigid motion. -/
theorem rigid_dot_direction (t : Generator 0) (E F : V → V) (x : V)
    (he : DifferentiableAt ℝ E x) (hf : DifferentiableAt ℝ F x)
    (pe : bracket t.field E x = 0) (pf : bracket t.field F x = 0) :
    along t.field (fun z => dot (E z) (F z)) x = 0 := by
  have dt : HasFDerivAt t.field t.rotation x := by simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
  have e : fderiv ℝ E x (t.field x)=t.rotation (E x) := by simpa only [bracket,dt.fderiv,sub_eq_zero] using pe
  have f : fderiv ℝ F x (t.field x)=t.rotation (F x) := by simpa only [bracket,dt.fderiv,sub_eq_zero] using pf
  have eq := dot_derivative (fun a z => E z a) (fun a z => F z a) t.field x
    (differentiableAt_pi.mp he) (differentiableAt_pi.mp hf)
  change along t.field (fun z => ∑ a,E z a * F z a) x = 0
  rw [eq]
  have eval (A : V → V) (dA : DifferentiableAt ℝ A x) (i : Fin 3) :
      along t.field (fun z => A z i) x = fderiv ℝ A x (t.field x) i :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp dA.hasFDerivAt i).fderiv) _
  simp only [eval E he,eval F hf,e,f,Finset.sum_add_distrib]
  exact t.skew _ _

/-- Vanishing of a scalar derivative along the motion propagates to a
principal derivative when the principal direction commutes with the motion. -/
theorem preserved_directional_reading (t : Generator 0) (E : V → V) (h : V → ℝ) (x : V)
    (sm : ContDiffAt ℝ 2 h x) (reg : DifferentiableAt ℝ E x)
    (fixed : along t.field h =ᶠ[𝓝 x] 0) (comm : bracket E t.field x=0) :
    along t.field (along E h) x=0 := by
  have dt : HasFDerivAt t.field t.rotation x := by simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
  have eq := commutes_on_scalar E t.field h x sm reg dt.differentiableAt
  rw [comm,map_zero,sub_eq_zero] at eq
  rw [←eq,along,fixed.fderiv_eq]; simp

/-- Preservation of a signed frame fixes its measured nine brackets, six
selected derivatives and two higher derivatives along the matched motion. -/
theorem matched_chart_state_derivative {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    fderiv ℝ (chartMeridianState f) f.point (t.field f.point) = 0 := by
  let E := eigenFrame d f.axes
  let B := measured E d
  obtain ⟨U,m,_,_,H⟩ := f.system pos inj
  have near := matched_chart_bracket_germ f s t pos inj push
  have bfix : ∀ᶠ z in 𝓝 f.point,∀ a,along t.field (fun w => B w a) z = 0 := by
    filter_upwards [H.op.mem_nhds m,eventually_eventually_nhds.mpr near] with z hz localLaw
    intro a
    let p := unpack (m := 3) (n := 3) a
    let X := bracket (E (lo p.1)) (E (hi p.1))
    have reg (i) : ContDiffAt ℝ 2 (E i) z := (H.he _ hz i).of_le (by decide)
    have smX : ContDiffAt ℝ 1 X z := (reg _).lieBracket_vectorField (reg _) (by decide)
    have cx := rigid_bracket_of_preserved_fields t (E (lo p.1)) (E (hi p.1)) z (reg _) (reg _)
      (localLaw.mono fun w h => h _) (localLaw.mono fun w h => h _)
    have cy : bracket t.field (E p.2) z=0 := sub_eq_zero.mpr (sub_eq_zero.mp (localLaw.self_of_nhds p.2)).symm
    have eq := rigid_dot_direction t X (E p.2) z (smX.differentiableAt le_rfl) ((reg _).differentiableAt (by decide)) cx cy
    change fderiv ℝ (fun w => dot (X w) (E p.2 w) / d p.2) z (t.field z) = 0
    have dotDiff : DifferentiableAt ℝ (fun w => dot (X w) (E p.2 w)) z := by
      apply DifferentiableAt.sum; intro i _
      exact (differentiableAt_pi.mp (smX.differentiableAt le_rfl) i).mul (differentiableAt_pi.mp ((reg _).differentiableAt (by decide)) i)
    simp only [div_eq_mul_inv,fderiv_mul_const dotDiff,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _ * along t.field (fun w => dot (X w) (E p.2 w)) z = 0
    rw [eq,mul_zero]
  have qfix : ∀ᶠ z in 𝓝 f.point,∀ a,along t.field (fun w => qValue E B w a) z = 0 := by
    filter_upwards [H.op.mem_nhds m,near,eventually_eventually_nhds.mpr bfix] with z hz c fix
    intro a
    exact preserved_directional_reading t _ _ z ((H.hx _ hz _).of_le (by decide))
      ((H.he _ hz _).differentiableAt (by simp)) (fix.mono fun w h => h _) (c _)
  have tfix (a) : along t.field (fun w => tauValue E B w a) f.point = 0 :=
    preserved_directional_reading t _ _ _ ((jet_smooth B _ (H.hx _ m) (H.he _ m) _).of_le (by decide))
      ((H.he _ m _).differentiableAt (by simp)) (qfix.mono fun w h => h _) (near.self_of_nhds _)
  have reg := (H.state_smooth m).differentiableAt (by simp)
  ext a
  rw [show fderiv ℝ (chartMeridianState f) f.point (t.field f.point) a =
    along t.field (fun z => chartMeridianState f z a) f.point from
      DFunLike.congr_fun ((hasFDerivAt_pi'.mp reg.hasFDerivAt a).fderiv.symm) _]
  induction a using @Fin.addCases 15 2
  · rename_i j; induction j using @Fin.addCases 9 6
    · rename_i i; simpa only [chartMeridianState,state17,state15,Fin.append_left,Pi.zero_apply] using bfix.self_of_nhds i
    · rename_i i; simpa only [chartMeridianState,state17,state15,Fin.append_left,Fin.append_right,Pi.zero_apply] using qfix.self_of_nhds i
  · rename_i i; simpa only [chartMeridianState,state17,Fin.append_right,Pi.zero_apply] using tfix i

/-- The actual measured rotation solves all seventeen normalized Killing
kernel equations, as a consequence of the matched physical germ. -/
theorem physical_meridian_killing_kernel {d : V} (f : BasedFrame d) (s t : Generator 0) (v : V)
    (r : ℝ) (pr : 0 < r) (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,v i • (radiusRulers f r 0).2.2.1 i) :
    motionColumns d (dilation r f.state) (Fin.snoc (fun i => v i/r) 0) = 0 := by
  obtain ⟨_,m,_,_,H⟩ := f.system pos inj
  have assembled : assemble (eigenFrame d f.axes) (fun _ => v) f.point=t.field f.point := by
    simpa [assemble,radiusRulers,chartReading] using (paired_mark_columns f r s t v push.self_of_nhds vel).symm
  change motionColumns d (dilation r (state17 _ _ _)) _ = _
  rw [scaled_killing_rows H m pr.ne' v,←variation_columns H m (fun _ => v) 0,variation,assembled]
  have fixed := matched_chart_state_derivative f s t pos inj push
  change dilation r (fderiv ℝ (chartMeridianState f) f.point (t.field f.point) + (0:ℝ) • _) = 0
  rw [fixed,zero_smul,add_zero]; ext j; simp [dilation]

end
end Ericksen.Plane
