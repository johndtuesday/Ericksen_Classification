import Ericksen.ProperPhysicalPhaseLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior


/-- Starting from a divergent physical sequence in a compact off-axis band,
one extracted tangent has the all-order Schur rate, quadratic scale bound,
vanishing scale fraction, and a nonzero C² subsequential phase germ. -/
theorem physical_proper_schur_limit {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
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
      let η:=properJetAmplitude Q m.toMarkedCylinder Y D
      (∃ r : ℝ,0<r ∧ ∃ N : ℕ,∀ k,UniformJets k (ball m.label r) (fun n x=>(β (n+N) x-m.E^2)/η (n+N)^2)) ∧
      (∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,ε n≤C*(η n)^2) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n=>ε n/η n) atTop (𝓝 0) ∧ ∃ r : ℝ,0<r ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : P → P,
        (∀ x∈ball m.label r,ContDiffAt ℝ 2 w x) ∧ C2Converges
          (fun n x=>(η (ψ n))⁻¹ • properDiskPhase Q m.toMarkedCylinder Y D (ψ n) x) w (ball m.label r) ∧
        ¬w =ᶠ[𝓝 m.label] fun _=>0 := by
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
  have rows n := And.intro (push (φ (Q.index n))) (And.intro (k1 (φ (Q.index n))) (k2 (φ (Q.index n))))
  have small:=tendsto_inv_atTop_zero.comp large
  have scale:=proper_physical_quadratic_scale Q pos inj (fun n=>nz _) a m Y D kp km survived large su tv rows
  exact ⟨φ,mono,u,v,Q,a,m,proper_physical_schur_rate Q pos inj (fun n=>nz _) a m Y D kp km small su tv rows,
    scale.1,proper_physical_amplitude_vanishes Q pos inj (fun n=>nz _) a m Y D kp km small su tv rows,scale.2,
    proper_physical_phase_limit Q pos inj (fun n=>nz _) a m Y D kp km survived large su tv rows⟩

end
end Ericksen.Plane.Dilation
