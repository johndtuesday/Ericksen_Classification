import Ericksen.ProperSymbolMargins
import Ericksen.ProperMeasuredJetSystem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- For a marked physical spiral with fixed longitudinal slopes in both
orientations, one disk and one tail support every finite order of the
phase normalized by its based value, free derivative and positive scale. -/
theorem proper_physical_free_jet_bound {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ r : ℝ,0<r ∧ ∃ N : ℕ,∀ k, UniformJets k (ball m.label r) (fun n z=>
      (properJetAmplitude Q m.toMarkedCylinder Y D (n+N))⁻¹ • properDiskPhase Q m.toMarkedCylinder Y D (n+N) z) := by
  obtain ⟨R,hR,_,J,eqs,jets⟩:=proper_tangent_three_equations Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let r:=min B.radius R
  have subB : ball m.label r⊆ball m.label B.radius:=ball_subset_ball (min_le_left ..)
  have subR : ball m.label r⊆ball m.label R:=ball_subset_ball (min_le_right ..)
  let w:=sourceSectionDevelopment m B 0 0 nz
  let h:=targetSectionDevelopment m B 0 0
  let S:=sourceOrbitSlice Q m.toMarkedCylinder
  let T:=targetOrbitSlice Q m.toMarkedCylinder
  let P₀:=fun n=>properRowSymbol (S n) (T n) Y D
  let P₁:=fun n=>properRowSymbol (T n) (S n) D Y
  have mn : m.M≠0:=by intro e;have v:=m.volume;rw [e,mul_zero,zero_mul] at v;norm_num at v
  have lim₀ (z) (hz : z∈ball m.label r) : Tendsto (fun n=>P₀ (n+J) z) atTop (𝓝 (spiralSymbol w h.velocity)):=
    (proper_symbol_converges w h Y D cu cv small small Q.material_nonzero one_ne_zero (subB hz)).comp (tendsto_add_atTop_nat J)
  have lim₁ (z) (hz : z∈ball m.label r) : Tendsto (fun n=>P₁ (n+J) z) atTop (𝓝 (spiralSymbol h w.velocity)):=
    (proper_symbol_converges h w D Y cv cu small small Q.spatial_nonzero mn (subB hz)).comp (tendsto_add_atTop_nat J)
  have nd:=spiral_normal_regular w h Q.material_nonzero Q.spatial_nonzero mn m.nonaffine
  obtain ⟨e,f,pe,pf,tail⟩:=proper_normal_margins
    (proper_jet_restriction subR (le_refl J) (jets 1).2.2.1)
    (proper_jet_restriction subR (le_refl J) (jets 1).2.2.2.1) lim₀ lim₁ nd.1 nd.2.ne
  obtain ⟨K,margin⟩:=eventually_atTop.mp tail
  let N:=K+J
  have le : J≤N:=Nat.le_add_left _ _
  have floor (n z) (hz : z∈ball m.label r) := margin (n+K) (Nat.le_add_left _ _) z hz
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let A:=properDiskCurlCoeff Q m.toMarkedCylinder Y D
  let f₀:=fun n=>properRowSource (S n) (T n) Y D kp (diagonal d).trace
  let f₁:=fun n=>properRowSource (T n) (S n) D Y km (diagonal d).adjugate.trace
  let F:=fun n z=>(![A (n+N) z,f₀ (n+N) z,-f₁ (n+N) z]:Sym)
  have shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ → P → E} {k}
      (j : UniformJets k (ball m.label R) (fun n=>q (n+J))) :=
    proper_jet_restriction subR le j
  have pr:=lt_min B.positive hR
  refine ⟨r,pr,N,?_⟩
  apply proper_measured_free_bound pr (fun n=>P₀ (n+N)) (fun n=>P₁ (n+N)) (fun n=>b (n+N)) F
    (fun n=>(g (Q.index (n+N))).scale) (fun n=>(proper_amplitude_positive Q m.toMarkedCylinder Y D _ (nz _)).1)
  · intro k
    refine ⟨shrink (jets k).2.2.1,shrink (jets k).2.2.2.1,shrink (jets k).1,UniformJets.pi isOpen_ball ?_⟩
    intro i;fin_cases i
    · exact shrink (jets k).2.1
    · exact shrink (q:=f₀) (jets k).2.2.2.2.1
    · exact (shrink (q:=f₁) (jets k).2.2.2.2.2).neg isOpen_ball
  · exact ⟨e,pe,fun n z hz=>by simpa only [N,Nat.add_assoc] using (floor n z hz).1⟩
  · exact ⟨f,pf,fun n z hz=>by simpa only [N,Nat.add_assoc] using (floor n z hz).2⟩
  · intro n z hz
    have eq:=eqs (n+N) (le.trans (Nat.le_add_left ..)) z (subR hz)
    refine ⟨eq.1,eq.2.1,?_⟩
    change fluxDiv _ _ _=_*(-_)
    rw [mul_neg];exact eq.2.2

end
end Ericksen.Plane.Dilation
