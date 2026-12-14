import Ericksen.NormalizedRotationImage
import Ericksen.RulerGermClosure
import Ericksen.PhysicalInverseGerms

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Both rulers in coordinates recentered at the mark with length unit r. -/
def radiusRulers {d : V} (g : BasedFrame d) (r : ℝ) : V → RulerData :=
  chartReading g.chart d g.axes r g.point

theorem radius_ruler_mark {d : V} (g : BasedFrame d) {r : ℝ} (pr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    (radiusRulers g r 0).1=dilation r g.state ∧
    (radiusRulers g r 0)∈boundedBasedData d ‖brackets (dilation r g.state)‖ ∧
    ∀ᶠ x in 𝓝 (0:V), spatialLaw (cartesianRate d) (radiusRulers g r) x := by
  obtain ⟨U,b,sub,sp,h⟩ := g.system pos inj
  have eq : (radiusRulers g r 0).1=dilation r g.state := by simp [radiusRulers,chartReading,BasedFrame.state]
  have gr := chart_grams g.chart d pos g.axes (sub b) (sp _ b).1 (sp _ b).2
  have pull : Tendsto (undilate g.point r) (𝓝 0) (𝓝 g.point) := by
    simpa [undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun z : V => g.point+r • z)).continuousAt (x:=0)).tendsto
  refine ⟨eq,⟨⟨eq ▸ scaledStates_dilate (h.state_mem_scaled b) pr,eq ▸ le_rfl⟩,?_,?_,?_⟩,?_⟩
  · simpa [radiusRulers,chartReading] using gr.1
  · simpa [radiusRulers,chartReading] using gr.2
  · change (radiusRulers g r 0).2.2.2=0
    simp [radiusRulers,chartReading]
  · exact (pull.eventually (h.op.mem_nhds b)).mono fun _ hz =>
      chartReading_equation g.chart d pos g.axes sub h sp g.point pr.ne' hz

/-- Equal changes of length in both rulers preserve the signed volume and the
ordered spectral frame as germs, at arbitrary positive radius. -/
theorem radius_ruler_strain {d : V} (g : BasedFrame d) {r : ℝ} (pr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ x in 𝓝 (0:V), let X := radiusRulers g r x
      (inverseMatrix d X).det=1 ∧ stateStrain d X=spatialB g.chart (undilate g.point r x) ∧
      (stateAxes d X).det=1 ∧ (stateAxes d X).transpose*stateAxes d X=1 ∧
      stateStrain d X=BlockStress.conjugate (stateAxes d X) (diagonal d) := by
  have pull : Tendsto (undilate g.point r) (𝓝 0) (𝓝 g.point) := by
    simpa [undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun z : V => g.point+r • z)).continuousAt (x:=0)).tendsto
  have target := g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase)
  filter_upwards [(radius_ruler_mark g pr pos inj).2.2,pull.eventually (inverse_strain_germ g.chart g.inc.1),
    pull.eventually g.frame,pull.eventually target] with x law inv fr mem
  let X := radiusRulers g r x
  have jm : inverseMatrix d X=jac (inverseCoord g.chart) (undilate g.point r x) := by
    rw [show inverseMatrix d X=_ from measured_inverse_matrix law]
    apply congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i)
    exact zoomMap_derivative _ _ pr.ne' ((g.chart.smoothInverse.contDiffAt
      (g.chart.openTarget.mem_nhds mem)).differentiableAt (by simp))
  have st : stateStrain d X=spatialB g.chart (undilate g.point r x) := by
    unfold stateStrain; rw [jm]; exact inv.2
  have ax : stateAxes d X=g.axes (undilate g.point r x) := by
    ext i j; exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (pos j)).ne'
  dsimp only
  change (inverseMatrix d X).det=1 ∧ _
  exact ⟨jm ▸ inv.1,st,ax ▸ fr.1,ax ▸ fr.2.1,ax ▸ st.trans fr.2.2.1⟩

/-- Lift a specified closure point to a convergent sequence of full based
ruler data. The subsequence keeps the original joint state and velocity limit. -/
theorem lift_rotation_closure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : P → BasedFrame d) (u : P → V) {z : Vec 17 × V}
    (hz : z∈closure (rotationReading (fun y => (g y).state) u '' {y | 0<y 0})) :
    ∃ y : ℕ → P, (∀ n,0<y n 0) ∧
      Tendsto (fun n => rotationReading (fun q => (g q).state) u (y n)) atTop (𝓝 z) ∧
      ∃ b : RulerData, b.1=z.1 ∧ gram b.2.1 d ∧ gram b.2.2.1 (fun _ => 1) ∧ b.2.2.2=0 ∧
        Tendsto (fun n => radiusRulers (g (y n)) (y n 0) 0) atTop (𝓝 b) := by
  obtain ⟨v,mem,cv⟩ := mem_closure_iff_seq_limit.mp hz
  choose y hy eq using mem
  have lim : Tendsto (fun n => rotationReading (fun q => (g q).state) u (y n)) atTop (𝓝 z) :=
    cv.congr fun n => (eq n).symm
  let X := fun n => radiusRulers (g (y n)) (y n 0) 0
  have mark (n) := radius_ruler_mark (g (y n)) (hy n) pos inj
  have state : Tendsto (fun n => (X n).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z |>.comp lim).congr fun n => (mark n).1.symm
  have comp := (compact_gram_columns d).prod ((compact_gram_columns (fun _ => 1)).prod
    (isCompact_singleton (x:=(0:V))))
  obtain ⟨b,hb,φ,mono,cl⟩ := comp.tendsto_subseq (x:=fun n => (X n).2) fun n => (mark n).2.1.2
  exact ⟨y ∘ φ,fun n => hy _,lim.comp mono.tendsto_atTop, (z.1,b),rfl,hb.1,hb.2.1,hb.2.2,
    (state.comp mono.tendsto_atTop).prodMk_nhds cl⟩

end
end Ericksen.Plane
