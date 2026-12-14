import Ericksen.PrincipalSimilarityRates
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The coefficient of X in the unit principal frame. -/
def netSpeed (L : Fin 3 → V → ℝ) (X : V → V) (i : Fin 3) (y : V) := netLapse L i y * X y i

/-- Resolve the directional derivative into its three measured principal speeds. -/
theorem net_along_speed_sum (L : Fin 3 → V → ℝ) (X : V → V) (q : V → ℝ) (y : V) :
    along X q y = ∑ i, netD L i q y * netSpeed L X i y := by
  calc
    _ = fderiv ℝ q y (∑ i, X y i • basisVector i) := by rw [basis_sum]; rfl
    _ = ∑ i, X y i * pd i q y := by simp [pd]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [net_pd_from_frame]; unfold netSpeed; ring

/-- The normalized principal frame acquires exactly the minus-convention rate. -/
theorem net_common_frame_bracket {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) :
    bracket X (netFrameField L i) y = γ • netFrameField L i y := by
  have col := net_common_axis_derivative reg inj rate i
  have der := ((reg i).hasFDerivAt.neg.exp.smul_const (basisVector i)).fderiv
  unfold bracket netFrameField
  rw [der,ContinuousLinearMap.map_smul]
  change _ - Real.exp (-L i y) • pd i X y = _
  rw [col]
  ext j
  simp [netAxisRate,along,Pi.smul_apply,smul_eq_mul]
  ring

/-- Product rule for an actual speed; the second term is the corresponding
Cartesian entry of the field derivative. -/
theorem net_speed_derivative {L : Fin 3 → V → ℝ} {y : V} {X : V → V} (i j : Fin 3)
    (reg : DifferentiableAt ℝ (L j) y) (diff : DifferentiableAt ℝ X y) :
    netD L i (netSpeed L X j) y = netD L i (L j) y * netSpeed L X j y +
      netLapse L j y * Real.exp (-L i y) * pd i X y j := by
  have comp := (hasFDerivAt_pi'.mp diff.hasFDerivAt j).fderiv
  change along _ (fun t=>netLapse L j t * X t j) y = _
  rw [Tilt.along_product _ (show DifferentiableAt ℝ (netLapse L j) y from reg.exp) (differentiableAt_pi.mp diff j)]
  change netLapse L j y * netD L i (fun t=>X t j) y + X y j * netD L i (netLapse L j) y = _
  rw [net_lapse_first i j reg,netD_eq]
  simp [pd,comp,netSpeed]
  ring

/-- The line brackets and both speed equations hold pointwise, including
where one or more measured speeds vanish. -/
theorem net_common_speed_equations {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) :
    bracket X (netFrameField L i) y = γ • netFrameField L i y ∧
    (∀ j,i≠j → netD L i (netSpeed L X j) y=netD L i (L j) y*netSpeed L X j y) ∧
    netD L i (netSpeed L X i) y= -γ-∑ j : Fin 3,if j=i then 0 else netD L j (L i) y*netSpeed L X j y := by
  refine ⟨net_common_frame_bracket reg inj rate i,fun j ne=>?_,?_⟩
  · simp [net_speed_derivative i j (reg j) rate.1,net_common_mixed_zero inj rate ne]
  · rw [net_speed_derivative i i (reg i) rate.1,net_metric_diagonal_rate i (reg i) (rate.2 _ (Or.inl rfl))]
    rw [netLapse,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,netAxisRate,net_along_speed_sum]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- The archived physical common-similarity component proposition on the
original neighborhood. Simple spectrum separates the two Lie equations. -/
theorem physical_common_similarity_components {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (_pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords, netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,bracket X (netFrameField L i) y=γ • netFrameField L i y ∧
    (∀ j,i≠j → netD L i (netSpeed L X j) y=netD L i (L j) y*netSpeed L X j y) ∧
    netD L i (netSpeed L X i) y= -γ-∑ j : Fin 3,if j=i then 0 else netD L j (L i) y*netSpeed L X j y := by
  filter_upwards [net.2.2.2,law] with y h hy
  exact net_common_speed_equations (fun i=>(h.1 i).differentiableAt (by decide)) (inv_injective.comp inj) hy
end
end Ericksen.OneTwist
