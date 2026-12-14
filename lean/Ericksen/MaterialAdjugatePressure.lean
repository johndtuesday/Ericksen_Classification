import Ericksen.SphericalPressureForms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private theorem chart_data (c : Chart) (iso : isochoric c) :
    ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 (placed c) x ∧ ContDiffAt ℝ 2 (inverseCoord c) (placed c x) ∧
      (chartJac (placed c) x).det=1 ∧ chartJac (inverseCoord c) (placed c x)*chartJac (placed c) x=1 := by
  obtain ⟨N,op,mem,sub,vol⟩:=iso
  filter_upwards [op.mem_nhds mem] with x hx
  have sm : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds (sub hx))).of_le (by decide)
  have si : ContDiffAt ℝ 2 (inverseCoord c) (placed c x) :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo x (sub hx)))).of_le (by decide)
  have df:=sm.differentiableAt (by norm_num)
  have di:=si.differentiableAt (by norm_num)
  refine ⟨sm,si,?_,?_⟩
  · rw [chartJac_eq df];exact vol x hx
  · rw [chartJac_eq df,chartJac_eq di]
    exact jac_mul_of_inverse_germ _ _ di df (Filter.mem_of_superset (c.openSource.mem_nhds (sub hx))
      fun z hz=>congrArg Material.coords (c.leftInv z hz))

/-- On an isochoric source chart the divergence of the adjugate Gram equals the
three actual Cartesian Laplacians of the inverse placement, composed with the placement. -/
theorem adjugate_material_laplacians (c : Chart) (iso : isochoric c) :
    ∀ᶠ x in 𝓝 c.base.coords,∀ i,divergence (fun z=>(pullMetric (placed c) z).adjugate) x i=
      vectorDiv (fun y=>chartJac (inverseCoord c) y i) (placed c x) := by
  let f:=placed c
  let g:=inverseCoord c
  have piola (i : Fin 3) : piolaFlux f (fun y=>chartJac g y i) =ᶠ[𝓝 c.base.coords]
      fun x=>(pullMetric f x).adjugate i := by
    filter_upwards [chart_data c iso] with x data
    have eq:=forward_eq_adjugate data.2.2.2 data.2.2.1
    change (chartJac f x).adjugate.mulVec (chartJac g (f x) i)=((chartJac f x).transpose*chartJac f x).adjugate i
    rw [show chartJac g (f x)=(chartJac f x).adjugate from eq,adjugate_mul_distrib,←adjugate_transpose]
    ext j;exact dotProduct_comm ..
  have all : ∀ᶠ x in 𝓝 c.base.coords,∀ i,piolaFlux f (fun y=>chartJac g y i) x=(pullMetric f x).adjugate i := eventually_all.mpr piola
  filter_upwards [chart_data c iso,eventually_eventually_nhds.mpr all] with x d germ
  intro i
  have di : DifferentiableAt ℝ (fun y=>chartJac g y i) (f x) := differentiableAt_pi.mpr fun j=>
    (((contDiffAt_pi.mp d.2.1 i).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  change vectorDiv (fun z=>(pullMetric f z).adjugate i) x=_
  rw [←Meridian.vector_div_of_germ (germ.mono fun z hz=>hz i),piola_divergence d.1 di,d.2.2.1,one_mul]

/-- A target pressure for the inverse Gram gives a material pressure for the
adjugate Gram. The inverse energy correction is subtracted before composition. -/
theorem adjugate_material_pressure (c : Chart) (iso : isochoric c) (Q : V → ℝ)
    (bal : pressureBalances (pullMetric (inverseCoord c)) Q (placed c c.base.coords)) :
    pressureBalances (fun x=>(pullMetric (placed c) x).adjugate)
      ((Q-gramEnergy (inverseCoord c)) ∘ placed c) c.base.coords := by
  let f:=placed c
  let g:=inverseCoord c
  have cont : ContinuousAt f c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [chart_data c iso,adjugate_material_laplacians c iso,cont.tendsto.eventually bal] with x d lap pressure
  have df := d.1.differentiableAt (by norm_num)
  have energy := gramEnergy_differentiableAt d.2.1
  have dp : DifferentiableAt ℝ (Q-gramEnergy g) (f x) := pressure.1.sub energy
  let L : V := fun j=>vectorDiv (fun y=>chartJac g y j) (f x)
  have grad (j : Fin 3) : fderiv ℝ (Q-gramEnergy g) (f x) (basisVector j)=
      ((chartJac g (f x)).transpose.mulVec L) j := by
    have h := gram_divergence d.2.1 j
    rw [pressure.2 j] at h
    change fderiv ℝ (fun y=>Q y-gramEnergy g y) (f x) _=_
    rw [fderiv_sub pressure.1 energy,ContinuousLinearMap.sub_apply]
    exact sub_eq_iff_eq_add.mpr (by convert h using 1;rw [add_comm];rfl)
  refine ⟨dp.comp x df,fun i=>?_⟩
  rw [lap]
  change L i=fderiv ℝ ((Q-gramEnergy g) ∘ f) x (basisVector i)
  rw [fderiv_comp x dp df,ContinuousLinearMap.comp_apply,differential_basis_sum]
  simp only [grad]
  have iden : (chartJac f x).transpose.mulVec ((chartJac g (f x)).transpose.mulVec L)=L := by
    rw [mulVec_mulVec,←transpose_mul,d.2.2.2,transpose_one,one_mulVec]
  have h := congrFun iden i
  rw [chartJac_eq df] at h
  simpa [Matrix.mulVec,dotProduct,Cartesian.jac,L,mul_comm] using h.symm

/-- The original incompressible predicate supplies both pressure potentials in
one and the same material chart, including the adjugate potential. -/
theorem paired_material_gram_pressures (c : Chart) (inc : incompressible c) :
    ∃ P Q : V → ℝ,pressureBalances (pullMetric (placed c)) P c.base.coords ∧
      pressureBalances (fun z=>(pullMetric (placed c) z).adjugate) Q c.base.coords := by
  obtain ⟨p,q,fwd,inv⟩:=metric_pressures_of_incompressible c inc
  exact ⟨p,_,fwd,adjugate_material_pressure c inc.1 q inv⟩

end
end Ericksen.Plane.Dilation
