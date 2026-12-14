import Ericksen.ProperPhysicalSchur
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Pointwise limit of the normalized squared-speed quotient on every
convergent normalized phase subsequence, with its source speed divisor. -/
theorem proper_quotient_schur_limit {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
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
    let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
    ∃ r : ℝ,0<r ∧ ∀ x∈ball m.label r,∀ (φ : ℕ → ℕ),StrictMono φ → ∀ y : P,
      Tendsto (fun n=>(properJetAmplitude Q m.toMarkedCylinder Y D (φ n))⁻¹ •
        properDiskPhase Q m.toMarkedCylinder Y D (φ n) x) atTop (𝓝 y) →
      Tendsto (fun n=>(properDiskQuotient Q m.toMarkedCylinder Y D (φ n) x-m.E^2)/
        (properJetAmplitude Q m.toMarkedCylinder Y D (φ n))^2) atTop
        (𝓝 (Real.exp (-(2*x 0))*((dot Q.v Q.v)^2/dot Q.u Q.u*quad (inverseForm G) y))) := by
  dsimp only
  obtain ⟨B,roots⟩:=proper_finite_axial_roots Q pos inj nz a m Y D kp km physical
  refine ⟨B.radius,B.positive,?_⟩;intro x hx φ inc y phase
  let S:=sourceOrbitSlice Q m.toMarkedCylinder
  let T:=targetOrbitSlice Q m.toMarkedCylinder
  let u:=fun n=>(properOrbitReading Y (S n) x).speed x
  let v:=fun n=>(properOrbitReading D (T n) x).speed x
  let b:=fun n=>properDiskPhase Q m.toMarkedCylinder Y D n x
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let A:=fun n=>horizontal ((properOrbitReading D (T n) x).metric x) ((properOrbitReading Y (S n) x).metric x) (m.E^2) (v n) (b n)
  let w:=sourceSectionDevelopment m B 0 0 nz
  let h:=targetSectionDevelopment m B 0 0
  have l:=proper_metric_converges w Y cu small Q.material_nonzero hx
  have t:=proper_metric_converges h D cv small Q.spatial_nonzero hx
  have diff : Tendsto b atTop (𝓝 0):=by
    simpa only [proper_reading_connection,sub_zero,properDiskPhase,b] using t.1.sub l.1
  have vl {p : ℕ → V} {q : V} (l : Tendsto p atTop (𝓝 q)) :
      Tendsto (fun n=>dot (p n) (p n)) atTop (𝓝 (dot q q)):=
    tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp l i).mul (tendsto_pi_nhds.mp l i)
  have ul : Tendsto u atTop (𝓝 (dot Q.u Q.u)):=vl (proper_velocity_converges w Y cu small hx)
  have tv : Tendsto v atTop (𝓝 (dot Q.v Q.v)):=vl (proper_velocity_converges h D cv small hx)
  have pu : dot Q.u Q.u≠0:=fun eq=>Q.material_nonzero (dotProduct_self_eq_zero.mp eq)
  have pv : dot Q.v Q.v≠0:=fun eq=>Q.spatial_nonzero (dotProduct_self_eq_zero.mp eq)
  have eig : ∀ᶠ n in atTop,(relativeBlock (A n) (b n) (u n) (v n) (m.E^2)).det=0:=by
    filter_upwards [ul.eventually_ne pu,tv.eventually_ne pv] with n nu nv;exact roots n x hx nu nv
  have al:=proper_horizontal_limit (m.E^2) _ t.2 l.2 diff tv
  have la:=schur_limit (A ∘ φ) (b ∘ φ) (u ∘ φ) (v ∘ φ) (η ∘ φ) (m.E^2) (x 0) (dot Q.v Q.v) _ y
    (proper_axial_pencil_regular a.frame m.toMarkedCylinder inj)
    (Eventually.of_forall fun n=>let a:=proper_amplitude_positive Q m.toMarkedCylinder Y D (φ n) (nz _);(a.1.trans_le a.2).ne')
    (inc.tendsto_atTop.eventually eig) (al.comp inc.tendsto_atTop) phase (tv.comp inc.tendsto_atTop)
  have final:=la.div (ul.comp inc.tendsto_atTop) pu
  have eq (n) : properDiskQuotient Q m.toMarkedCylinder Y D n x=v n/u n:=by
    simp only [properDiskQuotient,properSpeedSq,u,v,OrbitSection.speed,proper_reading_velocity,S,T]
  have same : (fun n=>((v (φ n)-m.E^2*u (φ n))/(η (φ n))^2)/u (φ n)) =ᶠ[atTop]
      fun n=>(properDiskQuotient Q m.toMarkedCylinder Y D (φ n) x-m.E^2)/(η (φ n))^2:=by
    filter_upwards [inc.tendsto_atTop.eventually (ul.eventually_ne pu)] with n ne
    rw [eq]
    field_simp [ne];ring
  apply (tendsto_congr' same).mp
  convert final using 2 <;> dsimp only [Function.comp_apply] <;> ring

end
end Ericksen.Plane.Dilation
