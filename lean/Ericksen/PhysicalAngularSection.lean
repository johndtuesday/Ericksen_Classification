import Ericksen.LocalSphericalQuotient

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- Physical data on the unit meridian. The scalar readings are specified
only along this one-dimensional section; no spherical quotient chart or
derivative of either scalar profile is given. -/
structure PhysicalAngularMark (d : V) (N y : ℝ → ℝ) (κ u : ℝ) where
  frame : BasedFrame d
  drift : ℝ
  target : V
  mark : frame.chart.base.coords=angularSphere (angularSection u)
  regularRadius : 0<target 0
  regularLatitude : target 2∈Ioo (-1:ℝ) 1
  targetPoint : placed frame.chart (angularSphere (angularSection u))=angularSphere target
  rotation : ∀ᶠ z in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) z ((Meridian.axisRotation 1).field z)=(Meridian.axisRotation κ).field (placed frame.chart z)
  dilation : ∀ᶠ z in 𝓝 frame.chart.base.coords,
    fderiv ℝ (placed frame.chart) z z=placed frame.chart z+drift • (Meridian.axisRotation κ).field (placed frame.chart z)
  readings : ∀ᶠ s in 𝓝 u,
    let p := placed frame.chart (angularSphere (angularSection s))
    N s=normRadius p^2 ∧ y s=axialCosine p

/-- Local normalized physical motions and the two actual unit-section
readings produce angular regularity and agreement on a full parameter
neighborhood with exactly the supplied angular profiles. -/
theorem physical_mark_produces_chart {d : V} {N y : ℝ → ℝ} {κ u : ℝ}
    (a : PhysicalAngularMark d N y κ u) (hu : u∈Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ 2 N u ∧ ContDiffAt ℝ 2 y u ∧ 0<N u ∧ y u∈Ioo (-1:ℝ) 1 ∧ Nonempty (AngularPhysicalChart d N y κ u) := by
  let q := angularSection u
  let f := placed a.frame.chart
  have sm : ContDiffAt ℝ 2 f a.frame.chart.base.coords :=
    (a.frame.chart.smooth.contDiffAt (a.frame.chart.openSource.mem_nhds a.frame.chart.hasBase)).of_le (by decide)
  have rot := a.rotation; have dil := a.dilation
  rw [a.mark] at sm rot dil
  obtain ⟨M,z,φ,reg,rz,dφ,pos,b,agree⟩ := local_spherical_quotient_from_motions f u κ a.drift a.target hu
    a.regularRadius a.regularLatitude a.targetPoint sm rot dil
  have ht : z u∈Ioo (-1:ℝ) 1 := b.symm ▸ a.regularLatitude
  have sec := angular_section_smooth.continuous.continuousAt (x:=u)
  have profiles : ∀ᶠ s in 𝓝 u,N s=M s ∧ y s=z s := by
    filter_upwards [a.readings,sec.eventually agree,reg.continuousAt.eventually (lt_mem_nhds pos),
      rz.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with s h equ hp hz
    let v := angularTransfer M z φ (angularSection s)
    have rad : v 0=Real.sqrt (M s) := one_mul _
    have t := angular_sphere_readings (q:=v) (rad.symm ▸ Real.sqrt_pos.mpr hp) hz
    have value : f (angularSphere (angularSection s))=angularSphere v := equ
    change N s=normRadius (f (angularSphere (angularSection s)))^2 ∧ y s=axialCosine (f (angularSphere (angularSection s))) at h
    rw [value,t.1,t.2,rad,Real.sq_sqrt hp.le] at h
    exact h
  have hN : N =ᶠ[𝓝 u] M := profiles.mono fun s h => h.1
  have hy : y =ᶠ[𝓝 u] z := profiles.mono fun s h => h.2
  refine ⟨reg.congr_of_eventuallyEq hN,rz.congr_of_eventuallyEq hy,hN.self_of_nhds.symm ▸ pos,hy.self_of_nhds.symm ▸ ht,?_⟩
  refine ⟨⟨a.frame,a.drift,φ,a.mark,a.rotation,a.dilation,dφ,?_⟩⟩
  filter_upwards [agree,(continuousAt_apply (π:=fun _ : Fin 3 => ℝ) (x:=q) (i:=2)).eventually profiles] with p eq h
  change f (angularSphere p)=angularSphere (angularTransfer N y φ p)
  change N (p 2)=M (p 2) ∧ y (p 2)=z (p 2) at h
  simpa only [angularTransfer,h.1,h.2,Function.comp_apply] using eq

/-- Physical germs realizing the common scalar readings on the unit
meridian give the calibrated quotient under the whole-interval bounds
and oriented boundary data. Profile differentiability and full local
quotient charts are derived from the actual matched motions. -/
theorem physical_meridian_profile_rigidity {d : V} (N y : ℝ → ℝ) (κ : ℝ) (hk : 0<κ)
    (marks : ∀ u ∈ Ioo (-1:ℝ) 1,Nonempty (PhysicalAngularMark d N y κ u))
    (bounds : ∃ m B : ℝ,0<m ∧ ∀ u ∈ Ioo (-1:ℝ) 1,m≤N u ∧ |N u|≤B)
    (ct : ContinuousOn y (Icc (-1) 1)) (south : y (-1)= -1) (north : y 1=1) :
    ∃ α γ : ℝ,0<α ∧ (∀ u ∈ Ioo (-1:ℝ) 1,N u=α+γ*u^2) ∧
      (∀ u ∈ Icc (-1:ℝ) 1,y u=u/(κ*α*Real.sqrt (α+γ*u^2))) ∧ (κ*α)^2*(α+γ)=1 := by
  have localData (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) := physical_mark_produces_chart (marks u hu).some hu
  exact physical_homogeneous_quotient_rigidity N y κ hk (fun u hu => (localData u hu).1.contDiffWithinAt)
    (fun u hu => ((localData u hu).2.1.differentiableAt (by norm_num)).differentiableWithinAt)
    (fun _ hu => (localData _ hu).2.2.2.1) bounds (fun u hu => (localData u hu).2.2.2.2) ct south north

end
end Ericksen.Plane
