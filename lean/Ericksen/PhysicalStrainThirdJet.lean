import Ericksen.PhysicalCartesianCoordinates
import Ericksen.CartesianStrainFaithful

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The strain of a physical placement from its Cartesian derivative, in one fixed basis. -/
def placementStrain (P : V → V) (z : V) : RulerColumns :=
  fun a b => dotProduct (fderiv ℝ P z (basisVector a)) (fderiv ℝ P z (basisVector b))

/-- Ordered Cartesian derivatives of an actual tensor field through order three. -/
def measuredThirdJet (C : V → RulerColumns) : V → StrainThree :=
  let e := fun (a : Fin 3) (_ : V) => basisVector a
  extendJet e (extendJet e (extendJet e C))

/-- The Gram of the three material Cartesian inputs in the current body gives
the fixed-basis strain tensor, using the spatial principal stretches. -/
theorem material_input_gram {d : V} (D : Mat) (T : V → RulerData) (y : V)
    (sg : gram (T y).2.1 d) (a b : Fin 3) :
    dotProduct (materialInputs D T a y) (materialInputs D T b y)=fixedStrain d (inMaterialRuler D (T y)) a b := by
  let A := (inMaterialRuler D (T y)).2
  let E := (T y).2.1
  change (∑ i,A i a • E i) ⬝ᵥ (∑ j,A j b • E j)=_
  have expand (U : V) (F : Fin 3 → V) : U ⬝ᵥ (∑ j,F j)=∑ j,U ⬝ᵥ F j := by
    simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]; rw [Finset.sum_comm]
  rw [expand]; simp only [dotProduct_smul,smul_eq_mul]
  have read (i : Fin 3) : (∑ j,A j a • E j) ⬝ᵥ E i=A i a*d i := by
    simpa only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination sg (fun j => A j a) i
  simp_rw [read]
  change _=(transpose A*diagonal d*(transpose A).transpose) a b
  rw [mul_apply]; simp only [mul_diagonal,transpose_apply,transpose_transpose,mul_comm]

/-- The state and frame obtained from the actual placement follow the three
material Cartesian fields. Their measured strain agrees with its Cartesian Gram as germs. -/
theorem actual_material_coordinates {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _ => 1)) :
    let T := radiusRulers f r
    let P := cartesianPlacement f r D
    let M := (inMaterialRuler D ∘ T) ∘ P
    ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ M z ∧
      (∀ a,fderiv ℝ M z (basisVector a)=materialRate d a (M z)) ∧ placementStrain P z=fixedStrain d (M z) := by
  intro T P M
  have near : Tendsto P (𝓝 (0:V)) (𝓝 (0:V)) := by
    simpa only [cartesian_placement_zero] using (cartesian_placement_smooth f r D).continuousAt.tendsto
  filter_upwards [near.eventually (physical_ruler_laws f hr pos inj),cartesian_placement_inputs f hr pos inj D ort] with z g hz
  obtain ⟨law,sg,_,_⟩ := g
  have outer := (inMaterialRuler D).differentiableAt.comp _ law.1
  refine ⟨outer.comp z hz.1,fun a => ?_,?_⟩
  · change fderiv ℝ ((inMaterialRuler D ∘ T) ∘ P) z _=_
    rw [fderiv_comp _ outer hz.1,ContinuousLinearMap.comp_apply,hz.2]
    exact material_input_rate d D T (fun i => (pos i).ne') law sg a
  · funext a b; unfold placementStrain; rw [hz.2,hz.2]
    exact material_input_gram D T _ sg a b

/-- All orders through three agree as germs on a single actual material
Cartesian neighborhood, using the original deformation in the chosen ruler. -/
theorem physical_third_jet_germ {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) (ort : gram D (fun _ => 1)) :
    let P := cartesianPlacement f r D
    let M := (inMaterialRuler D ∘ radiusRulers f r) ∘ P
    measuredThirdJet (placementStrain P) =ᶠ[𝓝 (0:V)] cartesianStrainJet d ∘ M := by
  intro P M
  let e := fun (a : Fin 3) (_ : V) => basisVector a
  have h := actual_material_coordinates f hr pos inj D ort
  have patch := h.mono fun _ x => And.intro x.1 x.2.1
  have start : placementStrain P =ᶠ[𝓝 (0:V)] fixedStrain d ∘ M := h.mono fun _ x => x.2.2
  have one := (extend_congr e start).trans (extend_transport e (materialRate d) M patch (fixedStrain d) (fixed_strain_analytic d))
  have two := (extend_congr e one).trans (extend_transport e (materialRate d) M patch (strainFirst d)
    (fun X => (lower_strain_analytic d X).1))
  exact (extend_congr e two).trans (extend_transport e (materialRate d) M patch (strainSecond d)
    (fun X => (lower_strain_analytic d X).2))

/-- At an actual matched pure rotation the finite-state observation is exactly
the Cartesian third jet of the original normalized placement in its fixed based cylindrical ruler. -/
theorem physical_cartesian_reading {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (ss : s.spin≠0) (pure : dot s.spin s.translation=0) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=r^2*dot s.spin s.spin) :
    readCartesianState d (dot s.spin s.spin) (normMark f t r)=
      measuredThirdJet (placementStrain (cartesianPlacement f r (physicalDirections f s r))) 0 := by
  have eq := (physical_third_jet_germ f hr pos inj _ (physical_directions_gram f s hr ss pure pos inj rad)).self_of_nhds
  simpa only [Function.comp_apply,cartesian_placement_zero,physical_material_initial f s t hr pos inj push,
    readCartesianState] using eq.symm

end
end Ericksen.Plane.CylinderModes
