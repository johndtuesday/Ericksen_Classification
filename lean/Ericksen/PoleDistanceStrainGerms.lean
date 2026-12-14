import Ericksen.PoleDistanceCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Physical strain on the full rescaled angular cover. It is measured using
the actual placed chart at each lifted point, including the specified winding. -/
def poleZoomStrain {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (δ s : ℝ) (k : ℤ) (x : V) : Fin 3→V :=
  let z:=poleZoomLabel δ s k x
  inverseStrain (placed (g.frame z).chart) (tubeLogPosition z)

/-- The entire matrix of state-strain entries is analytic in the ruler state. -/
theorem pole_state_strain_analytic (d : V) : AnalyticOnNhd ℝ (fun b i j=>Frame.stateStrain d b i j : RulerData→Fin 3→V) univ := by
  intro b _
  exact analyticAt_pi_iff.mpr fun i=>analyticAt_pi_iff.mpr fun j=>(strain_entries_analytic d i j).1 b trivial

/-- On a neighborhood of each lifted point the rescaled tensor reads a single
actual compact ruler state at the physical Cartesian displacement from that point. -/
theorem pole_zoom_strain_germ {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (h : V→BasedFrame (fun i=>(d i)⁻¹))
    (hh : ∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x)
    (δ s : ℝ) (pd : 0<δ) (k : ℤ) (x : V) (M : ℝ) (bd : δ*‖brackets (h (poleZoomLabel δ s k x)).state‖≤M) :
    let e:=fun j=>(d j)⁻¹
    let X:=radiusRulers (h (poleZoomLabel δ s k x)) δ
    X 0∈boundedBasedData e M ∧
      (∀ᶠ y in 𝓝 (0:V),spatialLaw (cartesianRate e) X y) ∧
      poleZoomStrain g δ s k =ᶠ[𝓝 x] fun y=>Frame.stateStrain e (X (tubeLogPosition y-tubeLogPosition x)) := by
  intro e;let z:=poleZoomLabel δ s k
  let f:=h (z x)
  intro X
  obtain ⟨mem,law,read⟩:=rescaled_frame_observation (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) f δ M pd bd
  refine ⟨mem,law,?_⟩
  let p:=tubeLogPosition
  have atx : Tendsto (fun y=>p y-p x) (𝓝 x) (𝓝 0):=by simpa [p] using ((pole_log_position_analytic x).continuousAt.sub (show ContinuousAt (fun _ : V=>p x) x from continuousAt_const)).tendsto
  have un (y : V) : f.point+δ • (p y-p x)=p (z y):=by
    rw [show f.point=p (z x) from (hh _).2]
    dsimp only [p,z];rw [pole_zoom_position pd,pole_zoom_position pd,smul_sub];abel
  have inv : inverseCoord f.chart=placed (g.frame (z x)).chart:=by rw [show f.chart=_ from (hh _).1];rfl
  filter_upwards [(pole_zoom_label_continuous δ s k).continuousAt.eventually (g.coherent (z x)),atx.eventually read] with y ag eq
  dsimp only [Function.comp_apply] at eq
  rw [un y,inv] at eq
  unfold poleZoomStrain
  change inverseStrain (placed (g.frame (z y)).chart) (p (z y))=_
  refine Eq.trans ?_ eq
  unfold inverseStrain jac
  rw [ag.fderiv_eq (𝕜:=ℝ)]

/-- The finite observed strain is analytic everywhere on the lifted label space,
also at lifted marks where the bracket vanishes. -/
theorem pole_zoom_strain_analytic {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (h : V→BasedFrame (fun i=>(d i)⁻¹))
    (hh : ∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x)
    (δ s : ℝ) (pd : 0<δ) (k : ℤ) : AnalyticOnNhd ℝ (poleZoomStrain g δ s k) univ := by
  intro x _
  let e:=fun i=>(d i)⁻¹
  let M:=δ*‖brackets (h (poleZoomLabel δ s k x)).state‖
  have pm : 0≤M:=mul_nonneg pd.le (norm_nonneg _)
  let X:=radiusRulers (h (poleZoomLabel δ s k x)) δ
  obtain ⟨mem,law,read⟩:=pole_zoom_strain_germ pos inj g h hh δ s pd k x M le_rfl
  obtain ⟨r,pr,charts⟩:=uniform_joint_ruler_charts e (compact_boundedBasedData _ (isolated_both_rulers (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq))).1 pm)
  obtain ⟨H,fam⟩:=charts _ mem
  let v:=fun y=>tubeLogPosition y-tubeLogPosition x
  have av : AnalyticAt ℝ v x:=(pole_log_position_analytic x).sub analyticAt_const
  have atx : Tendsto v (𝓝 x) (𝓝 0):=by simpa [v] using av.continuousAt.tendsto
  have rep:=fam.self_of_nhds
  have aj:= (rep.1 (v x) (by simp [v,pr])).comp (f:=fun y : V=>(v y,X 0)) (av.prod analyticAt_const)
  apply ((pole_state_strain_analytic e _ trivial).comp aj).congr
  filter_upwards [read,atx.eventually (rep.2 X rfl law)] with y hy eq
  exact (hy.trans (congrArg (Frame.stateStrain e) eq.symm)).symm

end
end Ericksen.Plane.Dilation
