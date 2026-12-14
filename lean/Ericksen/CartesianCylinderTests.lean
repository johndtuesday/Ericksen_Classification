import Ericksen.MeridianJetProjection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- Exactly five projections of the based Cartesian tensor jet. Two entries
use first derivatives and three use the tensor value. -/
def jetSamples : StrainThree →L[ℝ] Modes :=
  {
    toFun := fun j => ![j.1.1.1 1 1,j.1.1.2 2 1 1,j.1.1.1 1 2,j.1.1.1 0 2,j.1.1.2 0 0 2]
    map_add' := by intro x y; funext i; fin_cases i <;> rfl
    map_smul' := by intro c x; funext i; fin_cases i <;> rfl
    cont := by
      apply continuous_pi; intro i; fin_cases i
      · change Continuous (fun j : StrainThree => j.1.1.1 1 1); fun_prop
      · change Continuous (fun j : StrainThree => j.1.1.2 2 1 1); fun_prop
      · change Continuous (fun j : StrainThree => j.1.1.1 1 2); fun_prop
      · change Continuous (fun j : StrainThree => j.1.1.1 0 2); fun_prop
      · change Continuous (fun j : StrainThree => j.1.1.2 0 0 2); fun_prop }

/-- On actual normalized marks all five ambient physical observations are
the indicated linear projections of the full measured Cartesian jet. -/
theorem actual_jet_samples {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (i : Fin 5) :
    observation d G i x=jetSamples (readCartesianState d G x) i := by
  have val := fixed_strain_initial d G x
  fin_cases i
  · exact (congrFun (congrFun val 1) 1).symm
  · exact meridian_strain_is_cartesian pos inj mem 1 1 1
  · exact (congrFun (congrFun val 1) 2).symm
  · exact (congrFun (congrFun val 0) 2).symm
  · exact meridian_strain_is_cartesian pos inj mem 0 0 2

/-- Restrict the full Cartesian strain differential to the ideal tangent. -/
def tangentStrainJet (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ) :=
  (fderiv ℝ (readCartesianState d G) p).toLinearMap.comp (idealTangent (actualLocus d G H k l) p).subtype

/-- This restricted linear map is injective at every actual marked state. -/
theorem tangent_strain_faithful {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) : Function.Injective (tangentStrainJet d G H k l p) := by
  intro u v eq
  exact Subtype.ext (cartesian_tangent_injective pos inj mem u.property v.property eq)

/-- On the full ideal tangent the physical five-coordinate differential
factors through the fixed linear projection of the Cartesian strain jet. -/
theorem tangent_jet_samples {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l : ℝ) (p : AugmentedIndex → ℝ) (u : idealTangent (actualLocus d G H k l) p) :
    observedDifferential d G H k l p u=jetSamples (tangentStrainJet d G H k l p u) := by
  funext i
  let π := (ContinuousLinearMap.proj i : Modes →L[ℝ] ℝ).comp jetSamples
  have germ : observation d G i =ᶠ[𝓝[actualLocus d G H k l] p] π ∘ readCartesianState d G :=
    mem_of_superset self_mem_nhdsWithin (fun _ hx => actual_jet_samples pos inj hx i)
  have aj := read_cartesian_analytic d G p
  have eq := scalar_tangent_identity u.property (observation_analytic d G i p) ((π.analyticAt _).comp aj) germ
  rw [fderiv_comp _ π.differentiableAt aj.differentiableAt,π.fderiv,ContinuousLinearMap.comp_apply] at eq
  exact eq

/-- Five-coordinate visibility at an actual mark is equivalent to separation
of the image of its Cartesian tangent jets by the five fixed samples. -/
theorem cartesian_visibility_iff {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) :
    (∀ u : idealTangent (actualLocus d G H k l) p,(∀ i,fderiv ℝ (observation d G i) p u.val=0) → u=0) ↔
    ∀ w∈LinearMap.range (tangentStrainJet d G H k l p),jetSamples w=0 → w=0 := by
  let J := tangentStrainJet d G H k l p
  have obs := tangent_jet_samples pos inj G H k l p
  constructor
  · intro h w hw hz
    obtain ⟨u,rfl⟩ := hw
    exact (congrArg J (h u (fun i => congrFun ((obs u).trans hz) i))).trans (map_zero _)
  · intro h u flat
    apply tangent_strain_faithful pos inj mem
    rw [map_zero]
    apply h _ ⟨u,rfl⟩
    rw [←obs]; exact funext flat

/-- The four radial differential equations are equivalent to the radial
generator identity expressed solely in Cartesian tensor samples. -/
theorem cartesian_response_iff {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l K : ℝ) (p : AugmentedIndex → ℝ) (rf : stateField d G 0 p=0)
    (u : idealTangent (actualLocus d G H k l) p) :
    (∀ j,fderiv ℝ (radialResidual d G K j) p u.val=0) ↔
      jetSamples (tangentStrainJet d G H k l p (physicalOperator pos inj G H k l p 0 rf u))=
        responseGenerator K (jetSamples (tangentStrainJet d G H k l p u)) := by
  simpa only [tangent_jet_samples pos inj] using radial_tests_iff pos inj G H k l K p rf u

end
end Ericksen.Plane.CylinderModes
