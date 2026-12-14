import Ericksen.PolarQuadraticShellRatio

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff
local instance : NormedAddCommGroup Mat := inferInstanceAs (NormedAddCommGroup (Fin 3→V))
local instance : NormedSpace ℝ Mat := inferInstanceAs (NormedSpace ℝ (Fin 3→V))

/-- Read a material spectral projector from the reciprocal ruler's inverse
Jacobian. The two spectral lists refer to the forward and inverse chart. -/
def poleRulerProjector (d : V) (i a b : Fin 3) (X : RulerData) : ℝ :=
  let N:=inverseMatrix (fun j=>(d j)⁻¹) X
  principalProjector d (N.transpose*N) i a b

/-- This observable is analytic on the full space of reciprocal ruler data. -/
theorem pole_ruler_projector_analytic (d : V) (i a b : Fin 3) (X : RulerData) :
    AnalyticAt ℝ (poleRulerProjector d i a b) X := by
  let e:=fun j=>(d j)⁻¹
  let N:=inverseMatrix e
  let C:=fun x=>(N x).transpose*N x
  have en (p q : Fin 3) : AnalyticAt ℝ (fun x=>N x p q) X:=
    ((ContinuousLinearMap.proj p : V→L[ℝ]ℝ).analyticAt _).comp (inverseDifferential_analytic e (basisVector q) X trivial)
  have gram (p q : Fin 3) : AnalyticAt ℝ (fun x=>C x p q) X:=
    Finset.univ.analyticAt_sum fun j _=>(en j p).mul (en j q)
  have ac : AnalyticAt ℝ (fun x=>(C x : Fin 3→V)) X:=analyticAt_pi_iff.mpr fun p=>analyticAt_pi_iff.mpr fun q=>gram p q
  have adj:=(jet_stress_analytic true a b (C X)).comp ac
  unfold poleRulerProjector principalProjector
  exact ((analyticAt_const.mul (gram a b)).add (analyticAt_const.mul adj)).add analyticAt_const

/-- Every smooth Cartesian projector reading is the matching analytic
ruler observable as a germ after rescaling by the physical radius. -/
theorem pole_projector_ruler_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (h : BasedFrame (fun i=>(d i)⁻¹))
    (inv : h.chart=reciprocalChart f.chart) {r : ℝ} (pr : 0<r) (i a b : Fin 3) :
    (fun x=>materialProjectorStress d (placed f.chart) i (undilate h.point r x) a b)
      =ᶠ[𝓝 (0:V)] poleRulerProjector d i a b ∘ radiusRulers h r := by
  let e:=fun j=>(d j)⁻¹
  have law:=(radius_ruler_mark h pr (fun j=>inv_pos.mpr (pos j)) (fun _ _ eq=>inj (inv_injective eq))).2.2
  have ct : Tendsto (undilate h.point r) (𝓝 0) (𝓝 h.point):=by
    simpa [undilate] using ((continuous_const.add (continuous_const.smul continuous_id) : Continuous (fun z : V=>h.point+r • z)).continuousAt (x:=0)).tendsto
  filter_upwards [law,ct.eventually (h.chart.openTarget.mem_nhds (h.chart.mapsTo _ h.chart.hasBase))] with x hx mem
  have df:=(h.chart.smoothInverse.contDiffAt (h.chart.openTarget.mem_nhds mem)).differentiableAt (by simp)
  have jm : inverseMatrix e (radiusRulers h r x)=jac (inverseCoord h.chart) (undilate h.point r x):=by
    rw [show inverseMatrix e (radiusRulers h r x)=_ from measured_inverse_matrix hx]
    apply congrArg (fun T : V→L[ℝ]V=>fun k j=>T (basisVector j) k)
    exact zoomMap_derivative _ _ pr.ne' df
  have eq : inverseCoord h.chart=placed f.chart:=by rw [inv];rfl
  change DifferentiableAt ℝ (inverseCoord h.chart) _ at df
  rw [eq] at jm df
  change principalProjector d (pullMetric _ _) i a b=principalProjector d (_ * _) i a b
  change principalProjector d (pullMetric _ _) i a b=principalProjector d ((inverseMatrix e _).transpose*inverseMatrix e _) i a b
  unfold pullMetric;rw [chartJac_eq df,jm]

/-- With bounded rescaled brackets, each fixed ordered derivative of each
radius-rescaled actual projector entry is bounded at the mark. -/
theorem pole_bounded_projector_word {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {M : ℝ} (pm : 0≤M) (w : List (Fin 3)) (i a b : Fin 3) :
    ∃ K : ℝ,0≤K ∧ ∀ (f : BasedFrame d) (h : BasedFrame (fun j=>(d j)⁻¹)),h.chart=reciprocalChart f.chart →
      ∀ r : ℝ,0<r → r*‖brackets h.state‖≤M →
      |cartWord (fun j _=>basisVector j)
        (fun x=>materialProjectorStress d (placed f.chart) i (undilate h.point r x) a b) w 0|≤K := by
  let e:=fun j=>(d j)⁻¹
  let F:=poleRulerProjector d i a b
  let obs:=cartWord (cartesianRate e) F w
  have reg (v) (X : RulerData) :=cart_word_analytic (fun j=>cartesianRate_analytic e j X trivial) (pole_ruler_projector_analytic d i a b X) v
  have ct : Continuous obs:=continuous_iff_continuousAt.mpr fun x=>(reg w x).continuousAt
  have comp:=compact_boundedBasedData e (isolated_both_rulers (fun j=>inv_pos.mpr (pos j)) (fun _ _ eq=>inj (inv_injective eq))).1 pm
  obtain ⟨K,all⟩:=comp.exists_bound_of_continuousOn ct.continuousOn
  refine ⟨max 0 K,le_max_left ..,?_⟩;intro f h inv r pr bd
  obtain ⟨mem,law,_⟩:=rescaled_frame_observation (fun j=>inv_pos.mpr (pos j)) (fun _ _ eq=>inj (inv_injective eq)) h r M pr bd
  let Z:=radiusRulers h r
  have patch : ∀ᶠ x in 𝓝 (0:V),DifferentiableAt ℝ Z x ∧ ∀ j,fderiv ℝ Z x (basisVector j)=(1:ℝ) • cartesianRate e j (Z x):=by
    filter_upwards [law] with x hx;exact ⟨hx.1,fun j=>by rw [one_smul];exact hx.2 j⟩
  have eq:=((cart_word_congr _ (pole_projector_ruler_germ pos inj f h inv pr i a b) w).trans
    (scaled_word_transport _ _ Z 1 patch F (fun v=>Eventually.of_forall fun x=>(reg v (Z x)).differentiableAt) w)).self_of_nhds
  rw [eq];simp only [one_pow,one_mul]
  exact (all _ mem).trans (le_max_right ..)

end
end Ericksen.Plane.Dilation
