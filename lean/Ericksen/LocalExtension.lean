import Ericksen.DenseEquilibrium
import Ericksen.ElasticRegularity
import Ericksen.LocalPrimitive

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian

/-- The dense regular chart suffices at every allowed smooth Cartesian extension.
For each C³ law, continuous derivatives of the work extend the symmetry to a
smaller spatial neighborhood. The local primitive there supplies the pressure. -/
theorem incompressible_of_denseRegularEquilibrium (c : Chart) (dense : denseRegularEquilibrium c) :
    incompressible c := by
  refine ⟨isochoric_of_denseRegularEquilibrium c dense, ?_⟩
  obtain ⟨N,D,hN,hbase,hsource,_,hDN,hcl,he⟩ := dense
  intro Ω W hΩ hbaseΩ hW
  let f := fun x : V => (c.place ⟨x⟩).coords
  let inv := fun x : V => (c.inverse ⟨x⟩).coords
  let y₀ := (c.place c.base).coords
  let F := elasticWork c W
  have hy₀ : y₀ ∈ c.target := c.mapsTo _ c.hasBase
  have hInv : ContinuousAt inv y₀ := c.smoothInverse.continuousOn.continuousAt (c.openTarget.mem_nhds hy₀)
  have invBase : inv y₀ = c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have nearN : ∀ᶠ y in 𝓝 y₀, inv y ∈ N := hInv (hN.mem_nhds (invBase.symm ▸ hbase))
  have domain : ∀ᶠ y in 𝓝 y₀, tracePair (spatialB c y) ∈ Ω :=
    (tracePair_smooth c _ hy₀).continuousAt (hΩ.mem_nhds hbaseΩ)
  obtain ⟨U,hU,openU,baseU⟩ := mem_nhds_iff.mp
    (inter_mem (c.openTarget.mem_nhds hy₀) (nearN.and domain))
  have props (y : V) (hy : y ∈ U) :
      y ∈ c.target ∧ inv y ∈ N ∧ tracePair (spatialB c y) ∈ Ω := hU hy
  have smooth (y : V) (hy : y ∈ U) : ContDiffAt ℝ 1 F y :=
    elasticWork_smooth c W y (props y hy).1 (hW.contDiffAt (hΩ.mem_nhds (props y hy).2.2))
  let E := U ∩ (f '' D)
  have closureE : U ⊆ closure E := by
    intro y hy
    have H := props y hy
    have xmem : inv y ∈ c.source := hsource H.2.1
    have ct : ContinuousWithinAt f D (inv y) :=
      (c.smooth.continuousOn.continuousAt (c.openSource.mem_nhds xmem)).continuousWithinAt
    have im := ct.mem_closure_image (hcl H.2.1)
    have back : f (inv y) = y := congrArg Current.coords (c.rightInv y H.1)
    exact openU.inter_closure ⟨hy, back ▸ im⟩
  have onE (y : V) (hy : y ∈ E) : ∀ v w : V, fderiv ℝ F y v w = fderiv ℝ F y w v := by
    obtain ⟨hyU,x,hx,rfl⟩ := hy
    have hinc := (he x hx (hsource (hDN hx))).2
    obtain ⟨p,P,hP,hb,_,hp⟩ := hinc Ω W hΩ (props _ hyU).2.2 hW
    apply symmetric_of_pressure (smooth _ hyU) (p := p)
    filter_upwards [hP.mem_nhds hb] with v hv
    obtain ⟨_,hd,eq⟩ := hp v hv
    apply hd.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    conv_lhs => rw [← basis_sum u]
    conv_rhs => rw [← basis_sum u]
    simp only [map_sum, map_smul, F, elasticWork_basis]
    congr 1
    funext j
    exact congrArg (fun z : ℝ => u j • z) (eq j).symm
  have onU (y : V) (hy : y ∈ U) (v w : V) : fderiv ℝ F y v w = fderiv ℝ F y w v := by
    have continuous (v w : V) : ContinuousOn (fun z => fderiv ℝ F z v w) U := by
      intro z hz
      exact ((((smooth z hz).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))).continuousAt.continuousWithinAt
    have eq : EqOn (fun z => fderiv ℝ F z v w) (fun z => fderiv ℝ F z w v) E := fun z hz => onE z hz v w
    exact eq.of_subset_closure (continuous v w) (continuous w v) inter_subset_left closureE hy
  obtain ⟨p,hp⟩ := pressure_of_closed_form F y₀
    (Filter.mem_of_superset (openU.mem_nhds baseU) (fun y hy => ⟨smooth y hy,onU y hy⟩))
  obtain ⟨P,hP,po,pbase⟩ := mem_nhds_iff.mp (hp.and (openU.mem_nhds baseU))
  refine ⟨p,P,po,pbase,fun y hy => (props y (hP hy).2).1,?_⟩
  intro y hy
  have H := (hP hy).1
  refine ⟨(props y (hP hy).2).2.2,H.differentiableAt,fun i => ?_⟩
  rw [H.fderiv]
  exact (elasticWork_basis c W y i).symm

end
end Ericksen.Local
