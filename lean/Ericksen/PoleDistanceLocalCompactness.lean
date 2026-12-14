import Ericksen.MarkedSharpPolarBrackets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At any positive length scales with bounded length times bracket norm, a common
positive analytic chart radius works before the sequence is chosen. One subsequence
converges in all ordered Cartesian derivatives on the smaller closed ball. -/
theorem pole_distance_local_compactness (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (M : ℝ) (pm : 0≤M) :
    ∃ r>0,∀ (f : ℕ→BasedFrame d) (δ : ℕ→ℝ), (∀ n,0<δ n) → (∀ n,δ n*‖brackets (f n).state‖≤M) →
    ∃ (φ : ℕ→ℕ) (A : ℕ→V→RulerData) (T : V→RulerData),StrictMono φ ∧
      AnalyticOnNhd ℝ T (ball (0:V) r) ∧
      (∀ n,AnalyticOnNhd ℝ (A n) (ball (0:V) r) ∧ A n =ᶠ[𝓝 (0:V)]
        chartReading (f (φ n)).chart d (f (φ n)).axes (δ (φ n)) (f (φ n)).point) ∧
      ∀ w,TendstoUniformlyOn (fun n=>cartesianWord w (A n)) (cartesianWord w T) atTop (closedBall 0 (r/2)) := by
  obtain ⟨r,pr,lim⟩:=physical_radius_jet_limit (isolated_both_rulers pos inj).1 pos inj pm
  refine ⟨r,pr,?_⟩
  intro f δ pd bd
  obtain ⟨φ,mono,T,_,jet,_⟩:=lim f δ pd bd
  obtain ⟨A,rep,conv⟩:=jet.representatives
  exact ⟨φ,A,T,mono,jet.analytic,fun n=>⟨(rep n).1,(rep n).2.1⟩,fun w=>
    (conv w).mono (closedBall_subset_ball (half_lt_self pr))⟩

/-- The local pole-distance limit is a genuine analytic incompressible chart.
If a positive scaled bracket floor holds at the finite marks, its own frame
retains that floor at the base. -/
theorem pole_distance_realized_limit {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (M : ℝ) (pm : 0≤M) :
    ∃ r>0,∀ (g : ℕ→BasedFrame d) (δ : ℕ→ℝ) (m : ℝ), (∀ n,0<δ n) →
      (∀ n,δ n*‖brackets (g n).state‖∈Icc m M) →
      ∃ (φ : ℕ→ℕ) (T : V→RulerData) (f : BasedFrame d),StrictMono φ ∧
        RulerJetLimit d r (fun n=>radiusRulers (g (φ n)) (δ (φ n))) T ∧
        f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=(T 0).1 ∧ ‖brackets f.state‖∈Icc m M ∧
        inverseCoord f.chart=inverseProjection ∘ T ∧ f.axes=stateAxes d ∘ T ∧
        AnalyticOnNhd ℝ (placed f.chart) f.chart.source := by
  obtain ⟨r,pr,lim⟩:=physical_radius_jet_limit (isolated_both_rulers pos inj).1 pos inj pm
  refine ⟨r,pr,?_⟩;intro g δ m pd bd
  obtain ⟨φ,mono,T,mem,jet,f,pt,base,st,inv,axes,an⟩:=lim g δ pd (fun n=>(bd n).2)
  have ct : Continuous (fun x : RulerData=>‖brackets x.1‖):=by unfold brackets;fun_prop
  have cv:=ct.continuousAt.tendsto.comp (jet.at_mark pr)
  have b : m≤‖brackets (T 0).1‖:=by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds cv
    intro n
    change m≤‖brackets (radiusRulers _ _ 0).1‖
    rw [(radius_ruler_mark _ (pd _) pos inj).1,(block_dilation ..).1,norm_smul,Real.norm_of_nonneg (pd _).le]
    exact (bd _).1
  exact ⟨φ,T,f,mono,jet,pt,base,st,st ▸ ⟨b,mem.1.2⟩,inv,axes,an⟩

end
end Ericksen.Plane.Dilation
