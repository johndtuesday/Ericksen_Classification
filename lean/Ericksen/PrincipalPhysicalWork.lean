import Ericksen.PrincipalSimilarityPressures
import Ericksen.PrincipalSpinReadings
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The physical bends have weight gamma and the measured work entries
are first integrals of X. The result also includes diagonal log readings. -/
theorem physical_similarity_work_invariant {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j,along X (netD L i (L j)) y=γ*netD L i (L j) y ∧
      along X (netSimilarityWork L X i j) y=0 := by
  filter_upwards [net.2.2.2,law,eventually_eventually_nhds.mpr (physical_similarity_pressures_constant inj net law)]
    with y h rate const
  intro i j
  have reg := fun a=>(h.1 a).differentiableAt (by decide)
  have frame : ContDiffAt ℝ ∞ (netFrameField L i) y := (h.1 i).neg.exp.smul contDiffAt_const
  have bend : ContDiffAt ℝ ∞ (netD L i (L j)) y := by
    change ContDiffAt ℝ ∞ (fun t=>netD L i (L j) t) y
    simp_rw [netD_eq];exact (h.1 i).neg.exp.mul (pd_smooth (h.1 j) i)
  have speed : DifferentiableAt ℝ (netSpeed L X j) y := (reg j).exp.mul (differentiableAt_pi.mp rate.1 j)
  have comm:=commutes_on_scalar X (netFrameField L i) (L j) y ((h.1 j).of_le (by decide))
    rate.1 (frame.differentiableAt (by decide))
  have eq : along X (L j) =ᶠ[𝓝 y] fun _=>along X (L j) F.base.coords := const.mono fun _ hu=>hu j
  have zero : along (netFrameField L i) (along X (L j)) y=0 := by
    simp [along,eq.fderiv_eq]
  have k : along X (netD L i (L j)) y=γ*netD L i (L j) y := by
    rw [zero,sub_zero] at comm
    simpa only [net_common_frame_bracket reg (inv_injective.comp inj) rate,
      map_smul,smul_eq_mul,netD,along] using comm
  refine ⟨k,?_⟩
  unfold netSimilarityWork
  rw [Tilt.along_product X (bend.differentiableAt (by decide)) speed,k,net_similarity_speed_drift reg (inv_injective.comp inj) rate]
  ring

/-- In a volume-normalized chart the product of physical speeds equals the
product of the three coordinate components of X, including at zeros. -/
theorem net_speed_product_eq {L : Fin 3 → V → ℝ} (X : V → V) {y : V}
    (vol : ∑ i,L i y=0) : (∏ i,netSpeed L X i y) = ∏ i,X y i := by
  simp only [netSpeed,netLapse,Finset.prod_mul_distrib,←Real.exp_sum,vol,Real.exp_zero,one_mul]

/-- Product transport in each physical component field. The coefficient
is evaluated at the mark, and the equality holds across component zeros. -/
theorem physical_speed_product_transport {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,along (netComponentField X i) (fun t=>∏ a,netSpeed L X a t) y =
      -(γ+along X (L i) F.base.coords)*(∏ a,netSpeed L X a y) := by
  have eq:= net.2.2.2.mono fun _ h=>net_speed_product_eq X h.2.1
  filter_upwards [net.2.2.2,law,physical_similarity_pressures_constant inj net law,eventually_eventually_nhds.mpr eq]
    with y h rate const near
  intro i
  have reg:=fun a=>(h.1 a).differentiableAt (by decide)
  have dx:=differentiableAt_pi.mp rate.1
  have slot (j : Fin 3) : along (netComponentField X i) (fun t=>X t j) y =
      if j=i then X y i * netAxisRate L X γ i y else 0 := by
    unfold along
    rw [(hasFDerivAt_pi'.mp rate.1.hasFDerivAt j).fderiv]
    simp [net_field_derivative_entry reg (inv_injective.comp inj) rate,netComponentField,basisVector]
    split_ifs with e
    · subst j; rfl
    · rfl
  change fderiv ℝ _ y _ = _
  have peq : (fun t=>∏ a,netSpeed L X a t) =ᶠ[𝓝 y] (fun t=>∏ a,X t a) := near
  rw [peq.fderiv_eq,near.self_of_nhds]
  change along _ (fun t=>∏ j,X t j) y = _
  simp only [Fin.prod_univ_three]
  rw [Tilt.along_product _ ((dx 0).mul (dx 1)) (dx 2),Tilt.along_product _ (dx 0) (dx 1)]
  simp_rw [slot]
  fin_cases i <;> simp [netAxisRate,const] <;> ring

/-- Each coordinate component of the actual common field is affine in
its own principal coordinate, with the slope fixed at the physical mark. -/
theorem physical_common_field_affine {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,X y i = X F.base.coords i +
      netAxisRate L X γ i F.base.coords*(y i-F.base.coords i) := by
  let o:=F.base.coords
  have same:=physical_similarity_pressures_constant inj net law
  have near : ∀ᶠ y in 𝓝 o,∀ i : Fin 3,HasFDerivAt (𝕜:=ℝ) (fun t=>X t i-netAxisRate L X γ i o*t i) 0 y := by
    filter_upwards [net.2.2.2,law,same] with y h rate const
    intro i
    have a:=net_common_component_differential (fun k=>(h.1 k).differentiableAt (by decide)) (inv_injective.comp inj) rate i
    have b:=((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).const_mul (netAxisRate L X γ i o)
    simpa [netAxisRate,o,const] using a.sub b
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds o hr] with y hy
  intro i
  have eq:=Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (f:=fun t:V=>X t i-netAxisRate L X γ i o*t i)
    (convex_ball o r).isPreconnected (fun t ht=>(sub ht i).differentiableAt.differentiableWithinAt)
    (fun t ht=>(sub ht i).fderiv) hy (Metric.mem_ball_self hr)
  change X y i=X o i+netAxisRate L X γ i o*(y i-o i)
  dsimp only at eq
  linear_combination eq
end
end Ericksen.OneTwist
