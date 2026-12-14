import Ericksen.WeightedConeDimension

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility KillingFlow
open scoped ContDiff

/-- One common open target neighborhood on the original physical chart
carries the exact rank, rotation kernel, signed compatibility, graph
factorization and two-point orbit-fiber equivalence for the chosen pivot. -/
theorem twisting_projective_open_surface {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) {j : Fin 17} (nz : f.state j≠0) :
    let F := projectiveSlice j ∘ chartMeridianState f
    ∃ (c : StateOrbitBox F h.target f.point) (U : Set V),IsOpen U ∧ f.point∈U ∧ U⊆f.chart.target ∧
      (∀ x∈U,Module.finrank ℝ (LinearMap.range (fderiv ℝ F x).toLinearMap)=2 ∧
        LinearMap.ker (fderiv ℝ F x).toLinearMap=Submodule.span ℝ {h.target.field x} ∧
        F x=F (c.sectionMap (c.reading (F x))) ∧
        (fun i => (F x i : ℂ))∈compatibleSignedSection d j (pivotSign j f.state : ℂ)) ∧
      ∀ x∈U,∀ y∈U,F x=F y ↔ y=act h.target (c.clock y-c.clock x) x := by
  intro F
  obtain ⟨c⟩ := twisting_physical_orbit_box f pos inj h nz
  have rt := twisting_projective_rank_neighborhood f pos inj h nz
  have form := (orbit_box_image_graph c (physical_projective_smooth pos inj nz).continuousAt).1
  have sec := physical_signed_section_germ f pos inj nz
  have same := orbit_box_fibers c (state_killing_flow_invariance F _ _
    (physical_projective_orbit_null f pos inj _ _ h.matched nz))
  obtain ⟨P₁,nb₁,P₂,nb₂,all⟩ := mem_nhds_prod_iff.mp same
  have tgt : f.chart.target∈𝓝 f.point := f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)
  obtain ⟨U,sub,op,atU⟩ := mem_nhds_iff.mp (inter_mem tgt (inter_mem nb₁ (inter_mem nb₂ (rt.and (form.and sec)))))
  refine ⟨c,U,op,atU,fun _ h => (sub h).1,?_,?_⟩
  · intro x hx
    obtain ⟨k,g,v⟩ := (sub hx).2.2.2
    exact ⟨k.1,k.2,g,v⟩
  · intro x hx y hy
    have m : (x,y)∈P₁ ×ˢ P₂ := ⟨(sub hx).2.1,(sub hy).2.2.1⟩
    exact @all (x,y) m

end
end Ericksen.Plane
