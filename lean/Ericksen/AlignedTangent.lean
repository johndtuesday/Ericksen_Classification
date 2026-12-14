import Ericksen.TangentLogCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame

/-- The two specified translation velocities in the fixed motions of a single
regular F5 parameter germ. The common scalar is positive. -/
structure AlignedCylinder (c : Chart) (u v : V) extends MarkedCylinder c where
  σ : ℝ
  speed_positive : 0<σ
  material : u=σ • g.Q.mulVec (basisVector 2)
  spatial : v=(E*σ) • h.Q.mulVec (basisVector 2)
  nonaffine : K≠0 ∨ M^2≠1

/-- The two frames of the marked, nonaffine F5 row follow the specified
physical material and spatial translations at the same marked parameter. -/
theorem physical_aligned_cylinder {d T U u v y} (a : TranslationChartAt d T U u v y) (nu : u≠0) :
    Nonempty (AlignedCylinder a.frame.chart u v) := by
  let c:=a.frame.chart
  obtain ⟨b,σ,pos,ax⟩:=tangent_transverse_block_axis a nu
  obtain ⟨h,pose⟩:=angle_of_transverse_block_pose b
  obtain ⟨p,axis⟩:=coordinates_of_principal_angle_axis h
  obtain ⟨m,_,src,dst,different⟩:=axial_of_principal_coordinates p (a.nonaffine_forward _ c.hasBase)
  have mat : u=σ • m.g.Q.mulVec (basisVector 2) := by rw [←src,axis,pose,ax]
  have regular : DifferentiableAt ℝ (placed c) (p.params p.mark) := by
    rw [p.based]; exact (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).differentiableAt (by simp)
  rw [fderiv_comp p.mark regular (p.smooth.self_of_nhds.1.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,p.based,src] at dst
  have physical:=a.forward_translation c.base.coords c.hasBase
  change fderiv ℝ (placed c) c.base.coords u=v at physical
  rw [mat,map_smul,dst,smul_smul,mul_comm σ] at physical
  exact ⟨⟨m,σ,pos,mat,physical.symm,different p.unequal⟩⟩

/-- Every mark of the specified analytic tangent box admits physical F5
parameters aligned with the two fixed translations of the limit. -/
theorem analytic_aligned_cylinder {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (distinct : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) :
    ∀ y∈box.domain,∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y,
      Nonempty (AlignedCylinder a.frame.chart q.u q.v) := by
  intro y hy
  obtain ⟨a⟩:=q.physical_chart pos distinct nz hy
  exact ⟨a,physical_aligned_cylinder a q.material_nonzero⟩

end
end Ericksen.Plane
