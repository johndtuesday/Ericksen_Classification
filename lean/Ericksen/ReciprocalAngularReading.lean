import Ericksen.HomogeneousPhysicalQuotient
import Ericksen.PairedNormClassification

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase

/-- The squared norm of the actual inverse placement on an open Cartesian
target germ is the homogeneous field of the reciprocal profile. The scalar
identity is required only along the marked forward latitude germ. -/
theorem physical_reciprocal_norm_field {d : V} {N y M : ℝ→ℝ} {k u : ℝ}
    (a : AngularPhysicalChart d N y k u) (hu : u∈Ioo (-1:ℝ) 1) (hy : y u∈Ioo (-1:ℝ) 1)
    (pos : 0<N u) (cn : ContinuousAt N u) (cy : ContinuousAt y u)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 u] fun t=>(N t)⁻¹) :
    (fun z=>dot (inverseCoord a.frame.chart z) (inverseCoord a.frame.chart z))
      =ᶠ[𝓝 a.frame.point] homogeneousNormField M := by
  let c:=a.frame.chart
  let q:=angularSection u
  have hr : 0<q 0:=one_pos
  have hq : q 2=u:=rfl
  have ct : Tendsto angularSphere (𝓝 q) (𝓝 c.base.coords):=a.mark.symm ▸ (angular_sphere_smooth hu).continuousAt.tendsto
  have nh : map (placed c) (𝓝 c.base.coords)=𝓝 (placed c c.base.coords):=F3.place_map_nhds c c.hasBase
  change _ =ᶠ[𝓝 (placed c c.base.coords)] _
  rw [←nh]
  change ∀ᶠ x in 𝓝 c.base.coords,dot (inverseCoord c (placed c x)) (inverseCoord c (placed c x))=
    homogeneousNormField M (placed c x)
  rw [show c.base.coords=angularSphere q from a.mark,←angular_sphere_map_nhds hr hu]
  have lat : Tendsto (fun v : V=>v 2) (𝓝 q) (𝓝 u):=continuousAt_apply (x:=q) (i:=2) |>.tendsto
  have rad : Tendsto (fun v : V=>v 0) (𝓝 q) (𝓝 (q 0)):=continuousAt_apply (x:=q) (i:=0) |>.tendsto
  change ∀ᶠ v in 𝓝 q,dot (inverseCoord c (placed c (angularSphere v))) (inverseCoord c (placed c (angularSphere v)))=
    homogeneousNormField M (placed c (angularSphere v))
  filter_upwards [ct.eventually (c.openSource.mem_nhds c.hasBase),a.agreement,rad.eventually (lt_mem_nhds hr),
    lat.eventually (isOpen_Ioo.mem_nhds hu),lat.eventually (cn.eventually (lt_mem_nhds pos)),
    lat.eventually (cy.eventually (isOpen_Ioo.mem_nhds hy)),lat.eventually recip] with v mem same pr intv nv yv mv
  have back : inverseCoord c (placed c (angularSphere v))=angularSphere v:=congrArg Material.coords (c.leftInv _ mem)
  change placed c (angularSphere v)=angularSphere (angularTransfer N y a.longitude v) at same
  have sr:=angular_sphere_readings pr intv
  have tr:=angular_sphere_readings (q:=angularTransfer N y a.longitude v) (mul_pos pr (Real.sqrt_pos.mpr nv)) yv
  have sq : normRadius (angularSphere v)^2=dot (angularSphere v) (angularSphere v):=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
  rw [back,same,←sq,sr.1,homogeneousNormField,tr.1,tr.2]
  change (v 0)^2=(v 0*Real.sqrt (N (v 2)))^2*M (y (v 2))
  change M (y (v 2))=(N (v 2))⁻¹ at mv
  rw [mv,mul_pow,Real.sq_sqrt nv.le];field_simp [nv.ne']

end
end Ericksen.Variable
