import Ericksen.PhysicalProperPressureSystem

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The measured free scalar at the based label and the physical phase value
give the manuscript amplitude after adding the positive zoom scale. -/
def properJetAmplitude {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) : ℝ :=
  let S:=sourceOrbitSlice Q m n;let T:=targetOrbitSlice Q m n;let b:=properDiskPhase Q m Y D n
  ‖b m.label‖+|freePart (properRowSymbol S T Y D m.label) (properRowSymbol T S D Y m.label) (phaseJac b m.label)|+(g (Q.index n)).scale

/-- The marked amplitude dominates the scale and is strictly positive at a
nonzero bracket mark, even when both observed phase terms vanish. -/
theorem proper_amplitude_positive {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (nz : brackets (g (Q.index n)).state≠0) :
    0<(g (Q.index n)).scale ∧ (g (Q.index n)).scale≤properJetAmplitude Q m Y D n := by
  refine ⟨inv_pos.mpr (norm_pos_iff.mpr nz),?_⟩
  unfold properJetAmplitude;dsimp only;exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (abs_nonneg _))

/-- Wherever the two measured principal symbols are independent, the curl
and the two signed divergence readings reconstruct the whole first jet
up to exactly the measured free scalar. The lower-order terms differentiate
the actual varying symbols. -/
theorem proper_first_jet_split (P H : Ericksen.Phase.P → Sym) (b : Ericksen.Phase.P → Ericksen.Phase.P)
    (x : Ericksen.Phase.P) (ε A f h : ℝ) (dp : DifferentiableAt ℝ P x) (dh : DifferentiableAt ℝ H x)
    (db : DifferentiableAt ℝ b x) (nd : independent (P x) (H x))
    (curlEq : curl (phaseJac b x)=ε*A) (fp : fluxDiv P b x=ε*f) (fm : fluxDiv H b x= -(ε*h)) :
    phaseJac b x=particular (P x) (H x) (ε*A)
      (ε*f-(lowerCoeff P x 0*b x 0+lowerCoeff P x 1*b x 1))
      (-(ε*h)-(lowerCoeff H x 0*b x 0+lowerCoeff H x 1*b x 1))+
      freePart (P x) (H x) (phaseJac b x) • symRows (normal (P x) (H x)) := by
  rw [divergence_reading _ _ dp db] at fp
  rw [divergence_reading _ _ dh db] at fm
  simpa only [curlEq,eq_sub_of_add_eq fp,eq_sub_of_add_eq fm] using reconstruct _ _ nd (phaseJac b x)

end
end Ericksen.Plane.Dilation
