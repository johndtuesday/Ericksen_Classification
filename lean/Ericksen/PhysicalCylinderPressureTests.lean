import Ericksen.CylinderAngularResponse
import Ericksen.PhysicalPressureJetImage

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Taking the value component of the physical tangent jet gives precisely the
entrywise variation of the zeroth-order stress. -/
theorem tangent_jet_value (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ)
    (u : idealTangent (actualLocus d G H k l) p) :
    (tangentStrainJet d G H k l p u).1.1.1=matrixVariation (tensorValue d G) p u.val := by
  funext i j
  let f : StrainThree →L[ℝ] ℝ := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
  have eq : f ∘ readCartesianState d G=(fun x => tensorValue d G x i j) :=
    funext fun x => congrArg (fun M : RulerColumns => M i j) (fixed_strain_initial d G x)
  change _=fderiv ℝ (fun x => tensorValue d G x i j) p u.val
  rw [←eq,fderiv_comp _ f.differentiableAt (read_cartesian_analytic d G p).differentiableAt,f.fderiv]; rfl

/-- At a mixed block any physical tangent jet invisible to the five readings
already vanishes at order zero and satisfies every linearized pressure row through order three. -/
theorem unseen_jet_constraints {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {p} (mem : p∈actualLocus d G H k l)
    (block : cylindricalMatrix d G p=mixedStrainBlock a b h c) (mixed : h≠0) {w}
    (image : w∈LinearMap.range (tangentStrainJet d G H k l p)) (sol : jetSamples w=0) :
    w.1.1.1=0 ∧ ∀ row,fderiv ℝ (pressureJetRow G row) (readCartesianState d G p) w=0 := by
  refine ⟨?_,fun row => physical_pressure_jet_kernel pos inj G H k l p row image⟩
  obtain ⟨u,rfl⟩ := image
  rw [tangent_jet_value]
  have rd := tangent_jet_value d G H k l p u
  apply physical_block_value_kernel pos inj mem u.property block mixed
  · exact (congrArg (fun M : RulerColumns => M 1 1) rd).symm.trans (congrFun sol 0)
  · exact (congrArg (fun M : RulerColumns => M 1 2) rd).symm.trans (congrFun sol 2)
  · exact (congrArg (fun M : RulerColumns => M 0 2) rd).symm.trans (congrFun sol 3)

/-- The remaining two tests at the stationary mixed block. Detection is
needed only among jets with zero tensor value and satisfying all pressure
rows. The scalar radial equation concerns the radial-axial shear alone. -/
def remainingMixedTests (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ) : Prop :=
  (∀ w∈LinearMap.range (tangentStrainJet d G H k l p),w.1.1.1=0 →
    (∀ row,fderiv ℝ (pressureJetRow G row) (readCartesianState d G p) w=0) → jetSamples w=0 → w=0) ∧
    ∀ u : idealTangent (actualLocus d G H k l) p,fderiv ℝ (radialResidual d G 0 3) p u.val=0

/-- At a mixed stationary physical cylinder the combined test from the previous
release is exactly the restricted visibility test and the one remaining shear
response. Angular and axial diagonal positivity follow from the physical spectrum. -/
theorem mixed_tests_reduction {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {p} (mem : p∈actualLocus d G H k l) (block : cylindricalMatrix d G p=mixedStrainBlock a b h c)
    (mixed : h≠0) (rf : stateField d G 0 p=0) (zf : stateField d G 1 p=0) :
    let J := tangentStrainJet d G H k l p
    let K := angularResponseFactor a b h
    remainingMixedTests d G H k l p ↔
      (∀ w∈LinearMap.range J,jetSamples w=0 → w=0) ∧
      ∀ u,jetSamples (J (physicalOperator pos inj G H k l p 0 rf u))=responseGenerator K (jetSamples (J u)) := by
  intro J K
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  have nb : b≠0 := (diag 1).ne'
  have nc : c≠0 := (diag 2).ne'
  constructor
  · rintro ⟨detect,last⟩
    refine ⟨fun w hw zero => ?_,fun u => (cartesian_response_iff pos inj G H k l K p rf u).1 ?_⟩
    · obtain ⟨v,r⟩ := unseen_jet_constraints pos inj mem block mixed hw zero
      exact detect w hw v r zero
    · obtain ⟨r0,r1⟩ := angular_response_residuals pos inj mem block rf zf nb nc K u
      have r2 := mixed_third_radial_residual pos inj mem block mixed nb rf zf u
      intro j; fin_cases j
      · exact r0
      · exact r1
      · exact r2
      · exact last u
  · rintro ⟨detect,resp⟩
    exact ⟨fun w hw _ _ => detect w hw,fun u => ((cartesian_response_iff pos inj G H k l K p rf u).2 (resp u)) 3⟩

end
end Ericksen.Plane.CylinderModes
