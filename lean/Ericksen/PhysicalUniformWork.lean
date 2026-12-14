import Ericksen.PhysicalMiddleCharge
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- A fully coupled physical chart with nonvanishing middle charge has
uniformly positive normalized speeds and two-sided bounds on every
pairwise speed ratio over the full parameter plane. -/
theorem physical_uniform_work_ratios {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (middle : netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1≠0) :
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
    ∃ ε : ℝ,0<ε ∧ ∀ p i,ε≤(workRayPoint (S p)).2 i ∧ ∀ j,ε≤(S p).2 i/(S p).2 j ∧ (S p).2 i/(S p).2 j≤ε⁻¹ := by
  obtain ⟨a,b⟩:=physical_outer_work_charges lo hi L X F.base.coords coupled (fun i=>(initial i).ne')
  apply work_plane_uniform_ratios pos inj γ _ (physical_work_plane_continuation pos inj net law).2
    (physical_work_plane_positive pos inj net law initial)
  intro i;fin_cases i
  · exact a.ne'
  · exact middle
  · exact b.ne'

/-- If the normalized physical closure actually meets the boundary under
full coupling, the middle pole has a nonzero null lapse differential at
the original material mark. -/
theorem physical_boundary_null_lapse {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) {z : Vec 6 × V}
    (limit : z∈closure (range (fun p=>workRayPoint (workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords) p))))
    (boundary : ∃ i,z.2 i=0) :
    let o:=F.base.coords
    netWorkCharges (netWorkLambda d) (netOrderedWorks L X o) 1=0 ∧
      netLapseNorm L (fun i=>d i-d 1) 1 0 2 o=0 ∧ netLapseForm L 1 0 o≠0 ∧ netLapseForm L 1 2 o≠0 := by
  obtain ⟨j,h⟩:=boundary_requires_zero_charge pos inj γ _ (physical_work_plane_continuation pos inj net law).2
    (physical_work_plane_positive pos inj net law initial) limit boundary
  obtain ⟨a,b⟩:=physical_outer_work_charges lo hi L X F.base.coords coupled (fun i=>(initial i).ne')
  have m : netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1=0 := by
    fin_cases j
    · exact (a.ne' h).elim
    · exact h
    · exact (b.ne' h).elim
  exact ⟨m,coupled_null_middle_lapse inj L X _ ((net.2.2.2.self_of_nhds.1 1).differentiableAt (by decide))
    (initial 1).ne' coupled m⟩
end
end Ericksen.OneTwist
