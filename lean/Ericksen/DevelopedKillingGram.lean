import Ericksen.KillingSectionGram
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Remove the component of a developed displacement in the direction of Y. -/
def orbitNormalPart (Y u : V) := u-(dot u Y/dot Y Y) • Y

/-- Bilinear form obtained by orthogonal projection and division by squared Killing speed. -/
def normalizedKillingMetric (Y u v : V) := dot (orbitNormalPart Y u) (orbitNormalPart Y v)/dot Y Y

/-- Schur formula for the normalized quotient and orthogonality of each projected velocity. -/
theorem normalized_killing_projection (Y u v : V) (nz : dot Y Y≠0) :
    dot (orbitNormalPart Y u) Y=0 ∧ normalizedKillingMetric Y u v=
      dot u v/dot Y Y-(dot u Y/dot Y Y)*(dot v Y/dot Y Y) := by
  change dotProduct Y Y≠0 at nz
  change (u-(dotProduct u Y/dotProduct Y Y) • Y) ⬝ᵥ Y=0 ∧
    (u-(dotProduct u Y/dotProduct Y Y) • Y) ⬝ᵥ (v-(dotProduct v Y/dotProduct Y Y) • Y)/(Y ⬝ᵥ Y)=(u ⬝ᵥ v)/(Y ⬝ᵥ Y)-((u ⬝ᵥ Y)/(Y ⬝ᵥ Y))*((v ⬝ᵥ Y)/(Y ⬝ᵥ Y))
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm Y v]
  constructor <;> field_simp
  ring

/-- The developed horizontal and orbit columns have all three indicated
Gram readings in ordinary Cartesian coordinates. -/
theorem killing_section_columns (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (p : ℝ × ℝ)
    (met : ∀ u v,Tilt.derivativeMetric G (coverPlaneSlice p) u v=
      principalCoverMetric S 0 w (coverPlaneSlice p) u v) (h k : ℝ × ℝ) :
    let D:=fderiv ℝ G (coverPlaneSlice p)
    let b:=sectionEnergyWeights S w p
    let Y:=D (basisVector 2)
    dot Y Y=∑ i,b i ∧ dot (D (coverPlaneSlice h)) Y=b 0*h.1+b 1*h.2 ∧
    dot (D (coverPlaneSlice h)) (D (coverPlaneSlice k))=b 0*h.1*k.1+b 1*h.2*k.2 := by
  dsimp only
  change Tilt.derivativeMetric _ _ _ _=_ ∧ Tilt.derivativeMetric _ _ _ _=_ ∧ Tilt.derivativeMetric _ _ _ _=_
  simp only [met]
  simp [principalCoverMetric,principalCoverSpeed,principalCoverRead,sectionEnergyWeights,Fin.sum_univ_three,basisVector,coverPlaneSlice]

/-- The measured normalized Cartesian quotient has exactly the displayed
bilinear Gram formula, for either physical ruler, on both tangent arguments. -/
theorem developed_killing_quotient_gram (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (p : ℝ × ℝ)
    (positive : ∀ i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (met : ∀ u v,Tilt.derivativeMetric G (coverPlaneSlice p) u v=principalCoverMetric S 0 w (coverPlaneSlice p) u v)
    (h k : ℝ × ℝ) :
    let D:=fderiv ℝ G (coverPlaneSlice p)
    normalizedKillingMetric (D (basisVector 2)) (D (coverPlaneSlice h)) (D (coverPlaneSlice k))=
      killingSectionGram (killingShares S w p) h k := by
  dsimp only
  have r:=killing_section_columns S w G p met h k
  have t:=killing_section_columns S w G p met k h
  have tot : 0<∑ i,sectionEnergyWeights S w p i :=
    Finset.sum_pos (fun i _=>mul_pos (weights i) (sq_pos_of_pos (positive i))) Finset.univ_nonempty
  rw [(normalized_killing_projection _ _ _ (r.1.trans_ne tot.ne')).2,r.1,r.2.1,r.2.2,t.2.1]
  unfold killingSectionGram killingShares
  ring

end
end Ericksen.OneTwist
