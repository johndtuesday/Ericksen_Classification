import Ericksen.RealRulerTrialPressures

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix Compatibility CylinderModes

/-- Reconstruction from every real point of the actual infinite-word compatibility
locus. Both Cartesian origins, the measured 17-slot state, local universal
incompressible equilibrium and analytic placement are realized, including at singular points. -/
theorem analytic_physical_germ_of_real_state {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) (s : Vec 17) (real : s∈realStates d) :
    ∃ f : BasedFrame d,f.state=s ∧ f.point=0 ∧ f.chart.base.coords=0 ∧
      AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  have sp : Spectrum d:=⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  obtain ⟨r,T,pr,init,an,sol⟩:=analytic_rulers_of_real_state d sp (initialRealRulers d s) real
  have law (x : V) (hx : x∈ball 0 r):=(sol x hx).1
  have mark : (0:V)∈ball 0 r:=mem_ball_self pr
  have u0 : stateAxes d (T 0)=1:=by
    rw [init];ext i j;by_cases h : i=j
    · subst j;simp [stateAxes,initialRealRulers,diagonal_apply,one_apply,(Real.sqrt_pos.mpr (pos _)).ne']
    · simp [stateAxes,initialRealRulers,diagonal_apply,one_apply,h,Ne.symm h]
  have a0 : Matrix.det (T 0).2.2.1=1:=by rw [init];exact Matrix.det_one
  have cu : ContinuousAt (fun x=>Matrix.det (stateAxes d (T x))) 0:=
    (det_analytic_of_entries (fun i j=>(state_axes_analytic d i j _ trivial).comp (an 0 mark))).continuousAt
  have ca : ContinuousAt (fun x=>Matrix.det (T x).2.2.1) 0:=by
    apply (det_analytic_of_entries (M:=fun x=>(T x).2.2.1) _).continuousAt
    intro i j
    exact ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt _).comp (((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _).comp (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (an 0 mark)))))
  have pu:=cu.eventually (Ioi_mem_nhds (show 0<(stateAxes d (T 0)).det by rw [u0,det_one];norm_num))
  have pa:=ca.eventually (Ioi_mem_nhds (show 0<Matrix.det (T 0).2.2.1 by rw [a0];norm_num))
  have fits : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x ∧ rotationRulerConstraints d (T x):=by
    filter_upwards [ball_mem_nhds (0:V) pr,pu,pa] with x hx du da
    obtain ⟨hs,hm⟩:=canonical_ruler_cometrics d pos s pr init law x hx
    exact ⟨law x hx,canonical_ruler_strain d pos sp prod (T x) hs hm du da⟩
  have pressures:=real_ruler_trial_pressures d pos sp T (an _ mark) fits
  obtain ⟨e,pe,sub⟩:=Metric.mem_nhds_iff.mp (fits.and (ball_mem_nhds (0:V) pr))
  obtain ⟨f,zero,origin,_,_,state,analytic⟩:=chart_of_rotation_rulers pos pe
    (fun x hx=>an x (sub hx).2) (fun _ hx=>(sub hx).1.1) (fun _ hx=>(sub hx).1.2) pressures
  rw [init] at origin state
  exact ⟨f,state,zero,origin,analytic⟩

/-- At an admissible product-one spectrum the real word locus equals the image
of the measured state map; this is equality before taking a closure. -/
theorem real_state_iff_measured {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) (s : Vec 17) : s∈realStates d ↔ ∃ f : BasedFrame d,f.state=s := by
  constructor
  · intro real;obtain ⟨f,h,_,_,_⟩:=analytic_physical_germ_of_real_state pos inj prod s real;exact ⟨f,h⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨_,m,_,_,sys⟩:=f.system pos inj
    exact scaledStates_subset d (sys.state_mem_scaled m)

/-- Every normalized algebraic incidence point, with the signed velocity and
common rate already specified, has an analytic physical realization. -/
theorem full_incidence_realization {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (prod : (∏ i,d i)=1)
    {s : Vec 17} {v : V} {k : ℝ} (inc : (s,Fin.snoc v k)∈stateKernelSet d) :
    ∃ (f : BasedFrame d) (Y D : Generator k),f.state=s ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) ∧
      Y.field f.chart.base.coords=∑ i,v i • materialColumns f f.point i ∧
      readingLength (Y.field f.chart.base.coords)=1 ∧ ∀ i,directorSine f (Y.field f.chart.base.coords) i^2=1-(v i)^2 := by
  obtain ⟨f,hs,_,_,an⟩:=analytic_physical_germ_of_real_state pos inj prod s (scaledStates_subset d inc.1)
  obtain ⟨Y,D,law,vel,unit,angles,_⟩:=prescribed_normalized_incidence pos inj inc f hs
  exact ⟨f,Y,D,hs,an,law,vel,unit,angles⟩

/-- The full real zero-set inclusion in Lemma I.2. The derivative polynomial
vanishing on the normalized algebraic incidence forces the angle polynomial to vanish. -/
theorem full_incidence_zero_inclusion {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) {s : Vec 17} {v : V} {k : ℝ} (inc : (s,Fin.snoc v k)∈stateKernelSet d)
    (zero : MvPolynomial.eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d)=0) :
    MvPolynomial.eval (Sum.elim s (Fin.snoc v k)) alignmentAnglePoly=0 := by
  obtain ⟨f,h⟩:=(real_state_iff_measured pos inj prod s).mp (scaledStates_subset d inc.1)
  exact represented_alignment_polynomial_zero pos inj inc f h zero

end
end Ericksen.Plane.Dilation
