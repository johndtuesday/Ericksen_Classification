import Ericksen.ProperPhysicalFreeJet

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- An off-axis compact band of actual matched physical germs with diverging
brackets and fixed slopes supplies the all-order normalized phase bound and
the nonconstant quotient-speed first variation on the same extracted tangent. -/
theorem physical_proper_free_system {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ box : RulerBox d, ∀ (g : ℕ → BasedFrame d) (Y D : Generator 1) (q : V) (B : Set V) (kp km : ℝ),
    Y.field q=0 → IsCompact B → (∀ z∈B,Y.rotation z≠0) →
    (∀ n,(g n).chart.base.coords-q∈B) → (∀ n,brackets (g n).state≠0) →
    Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,
      fderiv ℝ (placed (g n).chart) x (Y.field x)=D.field (placed (g n).chart x)) →
    (∀ n,dot (divergence (pullMetric (placed (g n).chart)) (g n).chart.base.coords) (Y.field (g n).chart.base.coords)=kp) →
    (∀ n,dot (divergence (pullMetric (inverseCoord (g n).chart)) (g n).point) (D.field (g n).point)=km) →
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ (u v : V)
      (Q : AnalyticTranslationTangent box (g ∘ φ) (KillingData.generator (0,u)) (KillingData.generator (0,v)))
      (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
      (m : AlignedCylinder a.frame.chart Q.u Q.v),
      let β:=properDiskQuotient Q m.toMarkedCylinder Y D
      let ε:=fun n=>(g (φ (Q.index n))).scale
      (∃ r : ℝ,0<r ∧ ∃ N : ℕ,∀ k, UniformJets k (ball m.label r) (fun n z=>
        (properJetAmplitude Q m.toMarkedCylinder Y D (n+N))⁻¹ • properDiskPhase Q m.toMarkedCylinder Y D (n+N) z)) ∧
      Y.rotation Q.u≠0 ∧ properThreeEquationControl Q m Y D kp km ∧ (∃ r : ℝ,0<r ∧ ∀ z∈closedBall m.label r,
        Tendsto (fun n=>(β n z-β n m.label)/ε n) atTop (𝓝 (properSpiralProfile m Y D z))) ∧
      (∀ z C,¬ (properSpiralProfile m Y D =ᶠ[𝓝 z] fun _=>C)) ∧
      ∀ U∈𝓝 m.label, ∃ z∈U,properSpiralProfile m Y D z≠0 ∧ ∀ (η ref : ℕ → ℝ) (K : ℝ),
        (∀ᶠ n in atTop,|β n z-ref n|≤K*(η n)^2 ∧ |β n m.label-ref n|≤K*(η n)^2) →
        ∀ᶠ n in atTop,ε n≤(4*K/|properSpiralProfile m Y D z|)*(η n)^2 := by
  obtain ⟨box,extract⟩:=proper_band_spiral pos inj
  refine ⟨box,?_⟩;intro g Y D q B kp km cen cp off band nz high push k1 k2
  obtain ⟨φ,mono,u,v,spin,cu,cv,Q,qu,qv,charts⟩:=extract g Y D q B cen cp off band nz high push
  obtain ⟨a,⟨m⟩⟩:=charts 0 (mem_ball_self box.flow.time_pos)
  have base (f : BasedFrame d) : inverseCoord f.chart f.point=f.chart.base.coords:=
    congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have li := Q.increasing.tendsto_atTop
  have su : Tendsto (fun n=>Y.field (inverseCoord ((g ∘ φ) (Q.index n)).chart ((g ∘ φ) (Q.index n)).point)) atTop (𝓝 Q.u):=by
    simpa only [base,qu,Function.comp_apply] using cu.comp li
  have tv : Tendsto (fun n=>D.field ((g ∘ φ) (Q.index n)).point) atTop (𝓝 Q.v):=by
    simpa only [qv,Function.comp_apply] using cv.comp li
  have survived : Y.rotation Q.u≠0:=qu.symm ▸ spin
  have large:=high.comp (mono.comp Q.increasing).tendsto_atTop
  have sys:=proper_tangent_three_equations Q pos inj (fun n=>nz _) a m Y D kp km (tendsto_inv_atTop_zero.comp large) su tv
    (fun n=>⟨push _,k1 _,k2 _⟩)
  have bound:=proper_physical_free_jet_bound Q pos inj (fun n=>nz _) a m Y D kp km (tendsto_inv_atTop_zero.comp large) su tv
    (fun n=>⟨push _,k1 _,k2 _⟩)
  exact ⟨φ,mono,u,v,Q,a,m,bound,survived,sys,proper_disk_first_variation Q a m Y D (fun n=>nz _) large su tv,
    proper_profile_nonconstant m Y D survived Q.spatial_nonzero,
    proper_disk_scale_bound Q a m Y D survived (fun n=>nz _) large su tv⟩

end
end Ericksen.Plane.Dilation
