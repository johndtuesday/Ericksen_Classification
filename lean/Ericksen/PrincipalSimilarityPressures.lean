import Ericksen.PrincipalSimilarityLift
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The differential of a component of X is a scalar multiple of the
coordinate covector, with scalar fixed by the metric equations. -/
theorem net_common_component_differential {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) :
    HasFDerivAt (fun t=>X t i) (netAxisRate L X γ i y • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) y := by
  convert hasFDerivAt_pi'.mp rate.1.hasFDerivAt i using 1
  ext v; simp [net_field_derivative_entry reg inj rate,mul_comm]

/-- A pressure derivative mᵢ = X Lᵢ is differentiable from the original
regularity of L and differentiability of X. -/
theorem net_pressure_rate_differentiable {L : Fin 3 → V → ℝ} {y : V} {X : V → V}
    (i : Fin 3) (reg : ContDiffAt ℝ ∞ (L i) y) (diff : DifferentiableAt ℝ X y) :
    DifferentiableAt ℝ (along X (L i)) y :=
  ((reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply diff

/-- Symmetry of the second derivative of Xᶦ kills the transverse
derivatives of mᵢ. No C² hypothesis on X is needed. -/
theorem net_pressure_mixed_zero {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (inj : Function.Injective w)
    (loc : ∀ᶠ t in 𝓝 y,(∀ i,ContDiffAt ℝ ∞ (L i) t) ∧ netCommonRate L w X γ t)
    {i j : Fin 3} (ne : i≠j) : pd j (along X (L i)) y=0 := by
  have near := loc.mono fun t ht=>net_common_component_differential
    (fun k=>(ht.1 k).differentiableAt (by decide)) inj ht.2 i
  have dm:= (net_pressure_rate_differentiable i (loc.self_of_nhds.1 i) loc.self_of_nhds.2.1).hasFDerivAt
  have da : HasFDerivAt (netAxisRate L X γ i) (-fderiv ℝ (along X (L i)) y) y := by
    simpa [netAxisRate] using dm.const_sub (-γ)
  have sym:=second_derivative_symmetric_of_eventually near
    (da.smul_const (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) (basisVector j) (basisVector i)
  simpa [pd,basisVector,Ne.symm ne,ne] using sym

/-- Differentiating a locally zero sum in any prescribed direction gives
a zero sum of its readings. -/
theorem net_along_zero_sum {q : Fin 3 → V → ℝ} {y : V} (X : V → V)
    (reg : ∀ i,DifferentiableAt ℝ (q i) y) (zero : ∀ᶠ t in 𝓝 y,∑ i,q i t=0) :
    ∑ i,along X (q i) y=0 := by
  have eq : (fun t=>q 0 t+q 1 t+q 2 t)=ᶠ[𝓝 y] fun _=>0 := by simpa [Fin.sum_univ_three] using zero
  have h:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (X y)
  simpa only [Fin.sum_univ_three,along,fderiv_add ((reg 0).add (reg 1)) (reg 2),
    fderiv_add (reg 0) (reg 1),ContinuousLinearMap.add_apply,fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply] using h

/-- Volume normalization supplies the remaining longitudinal derivative,
so the full differential of each mᵢ vanishes. -/
theorem net_pressure_rate_differential_zero {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (inj : Function.Injective w)
    (loc : ∀ᶠ t in 𝓝 y,(∀ i,ContDiffAt ℝ ∞ (L i) t) ∧ netCommonRate L w X γ t)
    (vol : ∀ᶠ t in 𝓝 y,∑ i,L i t=0) (i : Fin 3) : fderiv ℝ (along X (L i)) y=0 := by
  have sum : ∀ᶠ t in 𝓝 y,∑ k,along X (L k) t=0 := by
    filter_upwards [loc,eventually_eventually_nhds.mpr vol] with t ht hv
    exact net_along_zero_sum X (fun k=>(ht.1 k).differentiableAt (by decide)) hv
  have dm := fun k=>net_pressure_rate_differentiable k (loc.self_of_nhds.1 k) loc.self_of_nhds.2.1
  have split (j : Fin 3) : pd j (along X (L i)) y=0 := by
    by_cases eq : i=j
    · subst j
      have eq:=net_along_zero_sum (fun _=>basisVector i) dm sum
      change ∑ k,pd i (along X (L k)) y = 0 at eq
      fin_cases i <;> simpa [Fin.sum_univ_three,net_pressure_mixed_zero inj loc (by decide : (0:Fin 3)≠1),
        net_pressure_mixed_zero inj loc (by decide : (0:Fin 3)≠2),net_pressure_mixed_zero inj loc (by decide : (1:Fin 3)≠0),
        net_pressure_mixed_zero inj loc (by decide : (1:Fin 3)≠2),net_pressure_mixed_zero inj loc (by decide : (2:Fin 3)≠0),
        net_pressure_mixed_zero inj loc (by decide : (2:Fin 3)≠1)] using eq
    · exact net_pressure_mixed_zero inj loc eq
  ext v
  rw [←basis_sum v,map_sum]
  change ∑ j,_ = _
  simp only [map_smul,smul_eq_mul]
  change ∑ j,v j*pd j (along X (L i)) y=0
  simp [split]

/-- The three pressure rates equal their actual marked values throughout
one real neighborhood of the original chart. -/
theorem physical_similarity_pressures_constant {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,along X (L i) y=along X (L i) F.base.coords := by
  have near := (net.2.2.2.and law).mono fun t ht=>And.intro ht.1.1 ht.2
  have vol := net.2.2.2.mono fun _ h=>h.2.1
  have both := (eventually_eventually_nhds.mpr near).and (eventually_eventually_nhds.mpr vol)
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp both
  filter_upwards [Metric.ball_mem_nhds F.base.coords hr] with t ht
  intro i
  apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball ..).isPreconnected _ _ ht (Metric.mem_ball_self hr)
  · intro v hv
    have h:=(sub hv).1.self_of_nhds
    exact (net_pressure_rate_differentiable i (h.1 i) h.2.1).differentiableWithinAt
  · exact fun v hv=>net_pressure_rate_differential_zero (inv_injective.comp inj) (sub hv).1 (sub hv).2 i
end
end Ericksen.OneTwist
