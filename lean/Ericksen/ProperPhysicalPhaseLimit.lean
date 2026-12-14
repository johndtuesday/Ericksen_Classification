import Ericksen.ProperCompactPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Off a rotating pole, a subsequence of actual amplitude-normalized
phases converges in C² on a disk to a form with nonzero germ at the label. -/
theorem proper_physical_phase_limit {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (spin : Y.rotation Q.u≠0)
    (high : Tendsto (fun n=>‖brackets (g (Q.index n)).state‖) atTop atTop)
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ r : ℝ,0<r ∧ ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ w : P → P,
      (∀ x∈ball m.label r,ContDiffAt ℝ 2 w x) ∧
      C2Converges (fun n x=>(properJetAmplitude Q m.toMarkedCylinder Y D (φ n))⁻¹ •
        properDiskPhase Q m.toMarkedCylinder Y D (φ n) x) w (ball m.label r) ∧
      ¬w =ᶠ[𝓝 m.label] fun _=>0 := by
  have small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨_,ratio⟩:=proper_physical_quadratic_scale Q pos inj nz a m Y D kp km spin high cu cv physical
  obtain ⟨R,pR,N,free⟩:=proper_physical_free_jet_bound Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨r,pr,_,J,_,raw⟩:=proper_tangent_three_equations Q pos inj nz a m Y D kp km small cu cv physical
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let T:=max N J
  have jets:=proper_jet_restriction (f:=fun n x=>(η n)⁻¹ • b n x) Subset.rfl (le_max_left N J) (free 3)
  obtain ⟨ψ,inc,w,reg,cvw⟩:=proper_compact_phase pR jets
  let φ:=fun n=>ψ n+T
  have mono : StrictMono φ:=fun _ _ lt=>Nat.add_lt_add_right (inc lt) _
  refine ⟨R/2,half_pos pR,φ,mono,w,reg,cvw,?_⟩
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let s₀:=sourceSectionDevelopment m B 0 0 nz
  let t₀:=targetSectionDevelopment m B 0 0
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  have src:=proper_symbol_converges s₀ t₀ Y D cu cv small small Q.material_nonzero one_ne_zero mark
  have tgt:=proper_symbol_converges t₀ s₀ D Y cv cu small small Q.spatial_nonzero mn mark
  refine proper_limit_nonzero (half_pos pR) (fun n=>b (φ n)) _ (fun n=>η (φ n)) _ _ _ _ w
    (fun n=>let h:=proper_amplitude_positive Q m.toMarkedCylinder Y D (φ n) (nz _); h.1.trans_le h.2)
    (fun n=>rfl) ?_ ((reg _ (mem_ball_self (half_pos pR))).differentiableAt (by decide))
    (ratio.comp mono.tendsto_atTop) (src.comp mono.tendsto_atTop) (tgt.comp mono.tendsto_atTop)
    (spiral_normal_regular s₀ t₀ Q.material_nonzero Q.spatial_nonzero mn m.nonaffine).1 cvw
  intro n
  exact ((proper_jet_restriction (f:=b) Subset.rfl (le_max_right N J) (raw 1).1).regular (ψ n) _ (mem_ball_self pr)).differentiableAt le_rfl

end
end Ericksen.Plane.Dilation
