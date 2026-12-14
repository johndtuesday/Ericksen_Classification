import Ericksen.ProperSectionSpectrum
import Ericksen.ProperSchurBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On one positive disk and one tail, every fixed spatial derivative of
the physical speed quotient minus the axial eigenvalue is bounded after
division by the square of the measured free-jet amplitude. -/
theorem proper_physical_schur_rate {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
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
      (properDiskQuotient Q m.toMarkedCylinder Y D (n+N) z-m.E^2)/(properJetAmplitude Q m.toMarkedCylinder Y D (n+N))^2) := by
  obtain ⟨B,roots⟩:=proper_finite_axial_roots Q pos inj nz a m Y D kp km physical
  obtain ⟨R,hR,F,free⟩:=proper_physical_free_jet_bound Q pos inj nz a m Y D kp km small cu cv physical
  let S:=sourceOrbitSlice Q m.toMarkedCylinder
  let T:=targetOrbitSlice Q m.toMarkedCylinder
  let w:=sourceSectionDevelopment m B 0 0 nz
  let h:=targetSectionDevelopment m B 0 0
  let s₀:=fun n x=>properOrbitReading Y (S n) x
  let t₀:=fun n x=>properOrbitReading D (T n) x
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let u:=fun n x=>(s₀ n x).speed x
  let v:=fun n x=>(t₀ n x).speed x
  let A:=fun n x=>horizontal ((t₀ n x).metric x) ((s₀ n x).metric x) (m.E^2) (v n x) (b n x)
  have nn (q : V) (ne : q≠0) : 0<dot q q:=lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>ne (dotProduct_self_eq_zero.mp eq.symm))
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  obtain ⟨I,src⟩:=proper_spiral_ruler_bounds w Y cu small (fun k=>(B.jets k).1) (nn _ Q.material_nonzero) one_ne_zero
  obtain ⟨H,tgt⟩:=proper_spiral_ruler_bounds h D cv small (fun k=>(B.jets k).2) (nn _ Q.spatial_nonzero) mn
  let J:=max I H
  have metricJets (j : ℕ) (hj : J≤j) (k : ℕ) (i : Fin 3) :
      UniformJets k (ball m.label B.radius) (fun n x=>A (n+j) x i):=by
    have l:=src j ((le_max_left ..).trans hj)
    have t:=tgt j ((le_max_right ..).trans hj)
    apply proper_horizontal_jets isOpen_ball (m.E^2) (t.metric k) (l.metric k) (t.speed k) _ i
    apply ((t.connection k).sub isOpen_ball (l.connection k)).congrOn isOpen_ball
    intro n x _;simp only [proper_reading_connection];rfl
  let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
  have lim x (hx : x∈ball m.label B.radius) :
      Tendsto (fun n=>A (n+J) x) atTop (𝓝 (Real.exp (2*x 0) • G)):=by
    have l:=proper_metric_converges w Y cu small Q.material_nonzero hx
    have t:=proper_metric_converges h D cv small Q.spatial_nonzero hx
    have diff : Tendsto (fun n=>b n x) atTop (𝓝 0):=by
      simpa only [proper_reading_connection,sub_zero,properDiskPhase,b] using t.1.sub l.1
    have vel:=proper_velocity_converges h D cv small hx
    have speed : Tendsto (fun n=>v n x) atTop (𝓝 (dot Q.v Q.v)):=
      tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp vel i).mul (tendsto_pi_nhds.mp vel i)
    exact (proper_horizontal_limit (m.E^2) _ t.2 l.2 diff speed).comp (tendsto_add_atTop_nat J)
  obtain ⟨δ,pδ,margin⟩:=proper_axial_margin (metricJets J le_rfl 1) lim (proper_axial_pencil_regular a.frame _ inj)
  obtain ⟨L,lo⟩:=eventually_atTop.mp margin
  let j:=max F (L+J)
  have jl : L+J≤j:=le_max_right .. 
  have jj : J≤j:=(Nat.le_add_left ..).trans jl
  have l:=src j ((le_max_left ..).trans jj)
  have t:=tgt j ((le_max_right ..).trans jj)
  let r:=min B.radius R
  have inB : ball m.label r⊆ball m.label B.radius:=ball_subset_ball (min_le_left ..)
  have inR : ball m.label r⊆ball m.label R:=ball_subset_ball (min_le_right ..)
  obtain ⟨us,pus,usc⟩:=l.speed_floor
  obtain ⟨vt,pvt,vtc⟩:=t.speed_floor
  have ub : Separated (ball m.label r) (fun n x=>u (n+j) x):=⟨us,pus,fun n x hx=>usc n x (inB hx)⟩
  have ab : Separated (ball m.label r) (fun n x=>discr (A (n+j) x)):=by
    refine ⟨δ,pδ,?_⟩;intro n x hx
    have ar : n+j=(n+j-J)+J:=by omega
    change δ≤|discr (A (n+j) x)|
    rw [ar];exact lo _ (by omega) x (inB hx)
  have rate k:=proper_schur_jets (k:=k) isOpen_ball (m.E^2) (fun n=>η (n+j))
    (fun i=>proper_jet_restriction (f:=fun n x=>A n x i) inB (le_refl j) (metricJets j jj k i))
    (proper_jet_restriction (f:=u) inB (le_refl j) (l.speed k))
    (proper_jet_restriction (f:=v) inB (le_refl j) (t.speed k))
    (proper_jet_restriction (f:=fun n x=>(η n)⁻¹ • b n x) inR (le_max_left ..) (free k)) ub ab
    (fun n x hx=>roots (n+j) x (inB hx) (abs_pos.mp (pus.trans_le (usc n x (inB hx))))
      (abs_pos.mp (pvt.trans_le (vtc n x (inB hx)))))
  refine ⟨r,lt_min B.positive hR,j,fun k=>(rate k).congrOn isOpen_ball ?_⟩
  intro n x _
  simp only [v,u,t₀,s₀,OrbitSection.speed,proper_reading_velocity,properDiskQuotient,properSpeedSq,S,T,η]

end
end Ericksen.Plane.Dilation
