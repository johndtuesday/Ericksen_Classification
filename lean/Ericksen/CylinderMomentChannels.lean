import Ericksen.AxialCylinderMoments

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The empty Cartesian word is the corrected strain reading in the screw ruler. -/
theorem screw_empty_word_tensor (d : V) (G : ℝ) (i j : Fin 3) :
    screwWord d G [] i j=fun x=>screwTensorReading d G 1 x i j := by
  funext x; rw [screw_strain_factor]; rfl

/-- At a block cylinder three entries detect the entire pitched tensor variation. The in-plane entry switches from angular strain to shear at zero coupling. -/
theorem pitched_block_value_kernel {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let X := matrixVariation (screwTensorReading d G 1) (pureCoreInclusion v) u.val
    X 0 2=0 → X 1 2=0 → X (if h=0 then 0 else 1) 1=0 → X=0 := by
  intro X rz az inside
  have member : pureCoreInclusion v∈screwLocus d G H k l := (pure_core_inclusion_apply v) ▸ pure_state_in_screw_locus mem
  obtain ⟨W,sk,eq⟩ := screw_strain_commutator pos inj member u.property
  rw [pure_screw_tensor,block] at eq
  change X=_ at eq
  obtain ⟨sym,zz,rr,xy⟩ := block_commutator_entries a b h c W sk
  rw [←eq] at sym zz rr xy
  have zeros : X 1 1=0 ∧ X 0 1=0 := by
    by_cases z : h=0
    · subst h
      refine ⟨?_,by simpa using inside⟩
      rw [eq]
      simp [mixedStrainBlock,mul_apply,vecMul,dotProduct,Fin.sum_univ_three,mul_comm]
    · have ang : X 1 1=0 := by simpa [z] using inside
      rw [ang,mul_zero] at xy
      exact ⟨ang,(mul_eq_zero.mp xy).resolve_left (mul_ne_zero (by norm_num) z)⟩
  have mirror (i j : Fin 3) : X j i=X i j := congrArg (fun N : Mat => N i j) sym
  ext i j; fin_cases i <;> fin_cases j <;> simp [rr,zeros.1,zz,az,rz,zeros.2,mirror 0 1,mirror 0 2,mirror 1 2]

/-- For variations with both pitch coordinates zero, corrected and raw angular strain have equal differential at the pure center. This is an ambient chain rule. -/
theorem zero_pitch_speed_variation (d : V) (G : ℝ) (v : AugmentedIndex → ℝ) (u : E₂₂)
    (zero : ∀ i,u (.inr i)=0) :
    matrixVariation (screwTensorReading d G 1) (pureCoreInclusion v) u 1 1=
      fderiv ℝ (stateStrain d G 1 1 ∘ screwCoreMap) (pureCoreInclusion v) u := by
  let F := fun x=>screwTensorReading d G 1 x 1 1
  let P := stateStrain d G 1 1 ∘ screwCoreMap
  have same : F ∘ pureCoreInclusion=P ∘ pureCoreInclusion := by
    funext z; exact congrArg (fun M : Mat=>M 1 1) (pure_screw_tensor d G z)
  have af : AnalyticAt ℝ F (pureCoreInclusion v) := by
    rw [show F=screwWord d G [] 1 1 from (screw_empty_word_tensor ..).symm];exact screw_word_analytic ..
  have ap : AnalyticAt ℝ P (pureCoreInclusion v) := (scalar_poly_analytic _ _).comp (screwCoreMap.analyticAt _)
  have der := congrArg (fun f=>fderiv ℝ f v) same
  dsimp only at der
  rw [fderiv_comp _ af.differentiableAt pureCoreInclusion.differentiableAt,fderiv_comp _ ap.differentiableAt pureCoreInclusion.differentiableAt,pureCoreInclusion.fderiv] at der
  have back : pureCoreInclusion (screwCoreMap u)=u := by funext i; cases i with | inl i => rfl | inr i => exact (zero i).symm
  have e := DFunLike.congr_fun der (screwCoreMap u)
  simpa only [ContinuousLinearMap.comp_apply,back] using e

/-- In axial orders zero, one and three the measured angular component of the radial cubic already vanishes for every pitched variation. -/
theorem speed_cubic_moments {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (m : ℕ) (order : m=0 ∨ m=1 ∨ m=3) :
    let o := pureCoreInclusion v
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let B := (pitchedOperator pos inj G H k l o 1 zf).toContinuousLinearMap
    ∀ u,matrixVariation (screwTensorReading d G 1) o (axialMoment B m (radialCubicResidual A u)).val 1 1=0 := by
  intro o A B u
  let T := idealTangent (screwLocus d G H k l) o
  let F := (fderiv ℝ (stateStrain d G 1 1 ∘ screwCoreMap) o).comp T.subtypeL
  have br : ∀ x,B (A x)-A (B x)=B x := pitched_operator_bracket pos inj G H k l o rf zf
  have ne (i : Fin 3) : mixedStrainBlock a b h c i i≠0 := by
    simpa only [←block] using (physical_strain_diagonal_pos pos inj mem i).ne'
  have eig : ∀ x,F (A x)=(-2:ℝ)*F x := pitched_speed_weight pos inj mem block rf zf (ne 1) (ne 2)
  have pitch (x : T) (i : Fin 2) : (A x).val (.inr i)= -x.val (.inr i) := pitched_operator_pitch_entries pos inj 0 rf x i
  have z (i : Fin 2) : (axialMoment B m (radialCubicResidual A u)).val (.inr i)=0 := by
    cases m with
    | zero =>
      change (A (A (A u))).val (.inr i)-(-2*(A (A u)).val (.inr i)+(A u).val (.inr i)+2*u.val (.inr i))=0
      simp only [pitch];ring
    | succ n => exact pitched_operator_pitch_entries pos inj 1 zf _ i
  rw [zero_pitch_speed_variation d G v _ z]
  let M := F.comp (axialMoment B m)
  have eigen (x : T) : M (A x)=(-2+(m:ℝ))*M x := axial_moment_weight A B br F (-2) eig m x
  change M (radialCubicResidual A u)=0
  simp only [radialCubicResidual,map_sub,map_add,map_smul,smul_eq_mul]
  rw [eigen (A (A u)),eigen (A u),eigen u]
  rcases order with e|e|e <;> subst m <;> push_cast <;> ring
end
end Ericksen.Plane.CylinderModes
