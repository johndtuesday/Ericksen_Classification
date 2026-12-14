import Ericksen.MovingPoleObservations

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The strain of the recovered physical chart is exactly the limiting ruler
strain near its marked origin. Only the inverse-coordinate identity and local
Cartesian equations enter the comparison. -/
theorem pole_realized_strain {d : V} (f : BasedFrame d) (T : V→RulerData) (at0 : f.point=0)
    (inv : inverseCoord f.chart=inverseProjection ∘ T)
    (law : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x) :
    spatialB f.chart =ᶠ[𝓝 (0:V)] Frame.stateStrain d ∘ T := by
  have read:=inverse_strain_germ f.chart f.inc.1
  change ∀ᶠ x in 𝓝 f.point,_ at read
  rw [at0] at read
  filter_upwards [read,law] with x hx eq
  rw [←hx.2,inv];unfold inverseStrain
  simp only [Function.comp_apply,Frame.stateStrain,measured_inverse_matrix eq]

/-- The cover limit and the local realized chart can be taken along the same
subsequence at moving marks. A supplied two-sided bracket bound is inherited by
the actual chart. Its measured strain agrees as a germ with the global tensor
expressed in the Cartesian coordinates recentered at the limiting mark. -/
theorem realized_pole_cover_germ {d c q U ω S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (h : V→BasedFrame (fun j=>(d j)⁻¹))
    (hh : ∀ x,(h x).chart=reciprocalChart (g.frame x).chart ∧ (h x).point=tubeLogPosition x)
    (sharp : ∀ l H : ℝ,0<l → l≤H → ∃ C>0,∀ u t s : ℝ,0<u → u≤min 1 l → |s|∈Icc l H →
      u*‖brackets (h ![Real.log u,t,s]).state‖≤C)
    (l H : ℝ) (pl : 0<l) (ord : l≤H) (δ s : ℕ→ℝ) (k : ℕ→ℤ) (pd : ∀ n,0<δ n)
    (small : Tendsto δ atTop (𝓝 0)) (heights : ∀ n,|s n|∈Icc l H)
    (z : ℕ→V) (o : V) (cz : Tendsto z atTop (𝓝 o)) (m M : ℝ)
    (band : ∀ n,δ n*‖brackets (h (poleZoomLabel (δ n) (s n) (k n) (z n))).state‖∈Icc m M) :
    let e:=fun j=>(d j)⁻¹
    let X:=fun n=>radiusRulers (h (poleZoomLabel (δ n) (s n) (k n) (z n))) (δ n)
    ∃ (L : V→(Fin 3→V)) (φ : ℕ→ℕ) (r : ℝ) (T : V→RulerData) (f : BasedFrame e),
      AnalyticOnNhd ℝ L univ ∧ StrictMono φ ∧ 0<r ∧ RulerJetLimit e r (X ∘ φ) T ∧
      f.point=0 ∧ f.chart.base.coords=0 ∧ ‖brackets f.state‖∈Icc m M ∧
      inverseCoord f.chart=inverseProjection ∘ T ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
      (∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n=>poleTensorWord w
        (poleZoomStrain g (δ (φ n)) (s (φ n)) (k (φ n)))) (poleTensorWord w L) atTop K) ∧
      L =ᶠ[𝓝 o] fun y=>spatialB f.chart (tubeLogPosition y-tubeLogPosition o) := by
  intro e X
  obtain ⟨L,ψ,anL,mψ,allK⟩:=physical_pole_cover_limit pos inj g h hh sharp l H pl ord δ s k pd small heights
  let frame:=fun n=>h (poleZoomLabel (δ n) (s n) (k n) (z n))
  have pm : 0≤M:=(mul_nonneg (pd 0).le (norm_nonneg _)).trans (band 0).2
  obtain ⟨r,pr,compact⟩:=pole_distance_realized_limit (fun i=>inv_pos.mpr (pos i)) (fun _ _ eq=>inj (inv_injective eq)) M pm
  obtain ⟨η,T,f,mη,jet,at0,base,_,br,inv,_,reg⟩:=compact (frame ∘ ψ) (δ ∘ ψ) m (fun n=>pd _) (fun n=>band _)
  let φ:=ψ ∘ η
  have mφ : StrictMono φ:=mψ.comp mη
  let B:=fun n=>poleZoomStrain g (δ (φ n)) (s (φ n)) (k (φ n))
  have all (K) (ck : IsCompact K) (w) : TendstoUniformlyOn (fun n=>poleTensorWord w (B n)) (poleTensorWord w L) atTop K:=
    (allK K ck w).seq_tendstoUniformlyOn η mη.tendsto_atTop
  refine ⟨L,φ,r,T,f,anL,mφ,pr,jet,at0,base,br,inv,reg,all,?_⟩
  have near:=pole_cover_matches_ruler tubeLogPosition (fun x _=>pole_log_position_analytic x) _ (pole_state_strain_analytic e)
    (z ∘ φ) o (cz.comp mφ.tendsto_atTop) B L (fun n=>pole_zoom_strain_analytic pos inj g h hh _ _ (pd _) _)
    (fun y=>(all {y} (isCompact_singleton) []).tendsto_at (mem_singleton y)) pr (X ∘ φ) T jet
    (fun n=>(pole_zoom_strain_germ pos inj g h hh _ _ (pd _) _ (z (φ n)) M (band _).2).2.2)
  have loc:=pole_realized_strain f T at0 inv (Filter.mem_of_superset (ball_mem_nhds _ pr) (fun y hy=>jet.law _ hy))
  have dest : Tendsto (fun y=>tubeLogPosition y-tubeLogPosition o) (𝓝 o) (𝓝 0):=by
    simpa using ((pole_log_position_analytic o).sub (analyticAt_const (v:=tubeLogPosition o))).continuousAt.tendsto
  exact near.trans (dest.eventually loc.symm)

end
end Ericksen.Plane.Dilation
