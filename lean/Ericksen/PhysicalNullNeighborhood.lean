import Ericksen.PhysicalNullBoundary
import Ericksen.MeridianRebasing
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- Rebase both principal charts and the original material deformation at
each nearby point, preserving the signed axes and the very same log lengths. -/
theorem physical_principal_net_rebase {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∃ (hF : y∈F.source) (hJ : y∈J.source) (g : BasedFrame d),
      g.axes=f.axes ∧ physicalPrincipalNet g (F.rebase y hF) (J.rebase y hJ) L := by
  let c := f.chart
  have ct := (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase)).continuousAt
  have mem := c.mapsTo _ c.hasBase
  have inv : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have li : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [← inv];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  have lf : Tendsto (placed F) (𝓝 F.base.coords) (𝓝 f.point) := net.1 ▸ ct.tendsto
  have hj : F.base.coords∈J.source := net.2.1 ▸ J.hasBase
  filter_upwards [(li.comp lf).eventually (based_meridian_rebase f),lf.eventually (c.openTarget.mem_nhds mem),
    F.openSource.mem_nhds F.hasBase,J.openSource.mem_nhds hj,eventually_eventually_nhds.mpr net.2.2.2]
    with y avail inside hF hJ localL
  obtain ⟨_,g,chg,axes⟩ := avail
  have pt : g.point=placed F y := by
    rw [BasedFrame.point,chg];exact congrArg Current.coords (c.rightInv _ inside)
  refine ⟨hF,hJ,g,axes,pt.symm,rfl,?_,?_⟩
  · rw [chg];exact net.2.2.1
  · simpa only [axes] using localL

/-- At a fully coupled mark with positive signed speeds the zero middle
lapse norm holds on an open neighborhood for either normalized similarity
rate. The pointwise exclusions are applied to rebased physical data. -/
theorem physical_similarity_null_neighborhood {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ∀ᶠ y in 𝓝 F.base.coords,netLapseNorm L (fun i=>d i-d 1) 1 0 2 y=0 ∧
      netLapseForm L 1 0 y≠0 ∧ netLapseForm L 1 2 y≠0 := by
  have reg := net.2.2.2.self_of_nhds.1
  have speed (i) : ContinuousAt (netSpeed L X i) F.base.coords :=
    (reg i).continuousAt.rexp.mul ((continuous_apply i).continuousAt.comp law.self_of_nhds.1.continuousAt)
  have bend (i j) : ContinuousAt (netD L i (L j)) F.base.coords := by
    rw [funext (netD_eq L i (L j))]; exact (reg i).continuousAt.neg.rexp.mul (pd_smooth (reg j) i).continuousAt
  have active (i j : Fin 3) : ∀ᶠ y in 𝓝 F.base.coords,i≠j → netD L i (L j) y≠0 := by
    by_cases ne : i=j
    · exact .of_forall fun _ e => (e ne).elim
    · exact ((bend i j).eventually_ne (coupled i j ne)).mono fun _ h _ => h
  filter_upwards [physical_principal_net_rebase net,eventually_eventually_nhds.mpr law,
    eventually_all.mpr (fun i => (speed i).eventually (lt_mem_nhds (initial i))),
    eventually_all.mpr (fun i => eventually_all.mpr (active i))] with y rebased rates speeds bends
  obtain ⟨hF,hJ,g,_,localNet⟩ := rebased
  exact (physical_similarity_null_lapse rate pos inj lo hi localNet rates speeds bends).2
end
end Ericksen.OneTwist
