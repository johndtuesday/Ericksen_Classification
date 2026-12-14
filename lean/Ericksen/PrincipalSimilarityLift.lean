import Ericksen.PrincipalSimilarityComponents
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The component field Zᵢ = Vᵢ eᵢ, expressed in unnormalized coordinates. -/
def netComponentField (X : V → V) (i : Fin 3) (y : V) : V := X y i • basisVector i

/-- The work entry uᵢⱼ on the physical chart. -/
def netSimilarityWork (L : Fin 3 → V → ℝ) (X : V → V) (i j : Fin 3) (y : V) :=
  netD L i (L j) y * netSpeed L X j y

/-- The two descriptions of the component field agree without division by a speed. -/
theorem net_component_field_eq (L : Fin 3 → V → ℝ) (X : V → V) (i : Fin 3) (y : V) :
    netSpeed L X i y • netFrameField L i y = netComponentField X i y := by
  simp [netSpeed,netLapse,netFrameField,netComponentField,smul_smul,Real.exp_neg,mul_right_comm]
  congr 1; field_simp

/-- Directional derivatives along the component field equal the speed
times the corresponding frame derivative, even at a zero. -/
theorem net_component_along (L : Fin 3 → V → ℝ) (X : V → V) (i : Fin 3) (q : V → ℝ) (y : V) :
    along (netComponentField X i) q y = netSpeed L X i y * netD L i q y := by
  unfold along netD
  rw [←net_component_field_eq L X i y,map_smul]
  rfl

/-- The three physical component fields commute pairwise. -/
theorem net_component_fields_commute {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (inj : Function.Injective w) (rate : netCommonRate L w X γ y) (i j : Fin 3) :
    bracket (netComponentField X i) (netComponentField X j) y=0 := by
  by_cases eq : i=j
  · subst j; simp [bracket]
  have der (a b : Fin 3) : fderiv ℝ (netComponentField X a) y (netComponentField X b y) =
      (X y b * pd b X y a) • basisVector a := by
    unfold netComponentField
    rw [((hasFDerivAt_pi'.mp rate.1.hasFDerivAt a).smul_const (basisVector a)).fderiv]
    simp [pd,smul_smul]
  rw [bracket,der,der,net_common_mixed_zero inj rate eq,net_common_mixed_zero inj rate (Ne.symm eq)]
  simp

/-- Evaluation of the full derivative on an arbitrary vector after
separation of the two rulers. -/
theorem net_field_derivative_entry {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (u : V) (j : Fin 3) :
    fderiv ℝ X y u j = u j * netAxisRate L X γ j y := by
  conv_lhs => rw [←basis_sum u,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ∑ i,u i * pd i X y j = _
  simp [net_common_axis_derivative reg inj rate,basisVector,mul_ite]

/-- The physical speeds have weight minus gamma along their common field. -/
theorem net_similarity_speed_drift {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i : Fin 3) :
    along X (netSpeed L X i) y = -γ * netSpeed L X i y := by
  unfold netSpeed netLapse
  rw [Tilt.along_product X (reg i).exp (differentiableAt_pi.mp rate.1 i)]
  unfold along
  rw [(hasFDerivAt_pi'.mp rate.1.hasFDerivAt i).fderiv,(reg i).hasFDerivAt.exp.fderiv]
  simp [net_field_derivative_entry reg inj rate,netAxisRate,along]
  ring

/-- Each of the three homogeneous speed-lift matrices, including the
cyclic counterpart of the two matrices printed in (S4). -/
def netSpeedMatrix (u : Fin 3 → Fin 3 → ℝ) (γ : ℝ) (i : Fin 3) : Mat :=
  fun j k => if j=i then (if k=i then -γ else -u k i) else (if k=i then u i j else 0)

/-- Actual directional derivatives of the speeds satisfy the homogeneous
matrix law (S4) in all three directions. -/
theorem net_similarity_speed_lift {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ i,DifferentiableAt ℝ (L i) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) (i j : Fin 3) :
    along (netComponentField X i) (netSpeed L X j) y =
      (netSpeedMatrix (fun a b=>netSimilarityWork L X a b y) γ i).mulVec (fun a=>netSpeed L X a y) j := by
  rw [net_component_along]
  obtain ⟨_,off,diag⟩ := net_common_speed_equations reg inj rate i
  by_cases eq : i=j
  · subst j
    rw [diag]
    fin_cases i <;> simp [netSpeedMatrix,netSimilarityWork,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  · rw [off j eq]
    simp [netSpeedMatrix,netSimilarityWork,mulVec,dotProduct,Ne.symm eq,ite_mul]
    ring
end
end Ericksen.OneTwist
