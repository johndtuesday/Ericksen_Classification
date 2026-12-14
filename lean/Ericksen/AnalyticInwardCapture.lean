import Ericksen.InwardCaptureTube

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
open scoped ContDiff
variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial chart with invertible derivative has an analytic local inverse,
with both inverse identities and the strict inverse derivative at the mark. -/
theorem unstable_analytic_inverse [CompleteSpace S] [CompleteSpace E]
    {Φ : S → E} (L : S ≃L[ℝ] E) (ana : AnalyticAt ℝ Φ 0) (fix : Φ 0=0)
    (lin : HasStrictFDerivAt Φ L.toContinuousLinearMap 0) :
    ∃ ψ,AnalyticAt ℝ ψ 0 ∧ RadialInverseGerm Φ L ψ := by
  let ψ := lin.localInverse Φ L 0
  have h := (ana.contDiffAt (n:=ω)).to_localInverse lin.hasFDerivAt (by simp)
  rw [fix] at h
  have an : AnalyticAt ℝ ψ 0 := h.analyticAt
  refine ⟨ψ,an,?_,an.contDiffAt,?_,lin.eventually_left_inverse,?_⟩
  · simpa only [←fix] using lin.localInverse_apply_image
  · have d := lin.to_localInverse
    rw [fix] at d
    exact d
  · simpa only [fix] using lin.eventually_right_inverse

/-- An analytic parameter and an analytic amplitude coordinate capture every
convergent orbit remaining in one common neighborhood of the stationary point. -/
theorem unstable_chart_with_capture [FiniteDimensional ℝ E] {R : E → E}
    (an : AnalyticAt ℝ R 0) (fix : R 0=0) {A : E →L[ℝ] E} (der : fderiv ℝ R 0=A) (sp : radialSplit A) :
    ∃ (H : growingSpace A → E) (q : E → growingSpace A),AnalyticAt ℝ H 0 ∧ H 0=0 ∧
      fderiv ℝ H 0=(growingSpace A).subtypeL ∧ AnalyticAt ℝ q 0 ∧
      (∀ᶠ x in 𝓝 0,q (H x)=x) ∧ (∀ᶠ x in 𝓝 0,fderiv ℝ H x x=R (H x)) ∧ InwardCaptureTube H q R := by
  obtain ⟨H,ah,mark,tan,law⟩ := unstable_analytic_chart an fix der sp
  let Φ := extendedUnstableChart A H
  let L := unstableCoordinates A sp
  have aΦ : AnalyticAt ℝ Φ 0 := (ah.comp (f:=Prod.fst) analyticAt_fst).add
    (((slowInput A+fastInput A).analyticAt _).comp (f:=Prod.snd) analyticAt_snd)
  have atSlice (x) : Φ (x,0)=H x := by simp [Φ,extendedUnstableChart]
  have origin : Φ 0=0 := (atSlice 0).trans mark
  have lin := unstable_coordinate_derivative A sp ah tan
  obtain ⟨ψ,ap,inv⟩ := unstable_analytic_inverse L aΦ origin lin
  let q := fun w => (ψ w).1
  have left : ∀ᶠ x in 𝓝 0,q (H x)=x := by
    have t : Tendsto (fun x : growingSpace A => (x,(0:stableDomain A))) (𝓝 0) (𝓝 0) :=
      continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [t.eventually inv.left] with x hx
    exact congrArg Prod.fst ((congrArg ψ (atSlice x)).symm.trans hx)
  have slice := pulledRadialField_on_slice (V:=id) inv mark (ah.eventually_analyticAt.mono fun _ h => h.differentiableAt) atSlice law
  have field := pulledRadialField_linearization inv origin fix lin (der ▸ an.hasStrictFDerivAt)
  refine ⟨H,q,ah,mark,tan,analyticAt_fst.comp ap,left,law,inward_capture_tube inv atSlice slice ?_⟩
  apply unstable_relative_error field _ (slice.mono fun _ h => congrArg Prod.snd h) (by norm_num)
  exact fun y => congrArg Prod.snd (unstable_transverse_linearization A sp y)

/-- At positive radii an arbitrary convergent orbit agrees with an analytic ray
through zero, even when the measured orbit was assigned a different value at zero. -/
theorem inward_free_ray_capture : InwardFreeRayCapture := by
  intro D _ _ _ R an fix sp f lim ode
  obtain ⟨H,q,ah,mark,_,_,_,_,W,near,tube⟩ := unstable_chart_with_capture an fix rfl sp
  obtain ⟨δ,dp,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((lim.eventually near).and ode)
  obtain ⟨a,rep⟩ := tube δ dp f lim (fun _ hr => (sub hr).1) (fun _ hr => (sub hr).2)
  refine ⟨fun r => H (r • a),ah.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp),?_,?_⟩
  · simpa using mark
  · filter_upwards [Ioo_mem_nhdsGT dp] with r hr
    exact (rep r hr).2

end
end Ericksen.Plane.CylinderModes
