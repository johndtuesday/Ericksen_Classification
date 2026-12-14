import Ericksen.CylinderObservedActions

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- A specified entry of the first derivative in the full measured third jet. -/
def firstComponent (a i j : Fin 3) : StrainThree →L[ℝ] ℝ :=
  (componentMap i j).comp ((ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))

/-- Any analytic formula for a physical first-jet entry on the actual locus may
be differentiated on its entire ideal tangent, including at singular marks. -/
theorem first_component_formula {d : V} {G H k l : ℝ} {o} (a i j : Fin 3)
    (u : idealTangent (actualLocus d G H k l) o) {f : (AugmentedIndex → ℝ) → ℝ} (af : AnalyticAt ℝ f o)
    (eq : ∀ x∈actualLocus d G H k l,(readCartesianState d G x).1.1.2 a i j=f x) :
    (tangentStrainJet d G H k l o u).1.1.2 a i j=fderiv ℝ f o u.val := by
  let π := firstComponent a i j
  have J := read_cartesian_analytic d G o
  have germ : π ∘ readCartesianState d G =ᶠ[𝓝[actualLocus d G H k l] o] f :=
    mem_of_superset self_mem_nhdsWithin eq
  have h := scalar_tangent_identity u.property ((π.analyticAt _).comp J) af germ
  rw [fderiv_comp _ π.differentiableAt J.differentiableAt,π.fderiv] at h
  exact h

/-- The infinitesimal angular rotation of a specified tensor entry is linear in the entire tensor. -/
def turningComponent (i j : Fin 3) : RulerColumns →L[ℝ] ℝ :=
  (![ -componentMap 1 j,componentMap 0 j,0] : Fin 3 → RulerColumns →L[ℝ] ℝ) i+
    (![ -componentMap i 1,componentMap i 0,0] : Fin 3 → RulerColumns →L[ℝ] ℝ) j

/-- The Cartesian angular part of the tangent jet is determined by the value
variation without any stationary hypothesis. -/
theorem tangent_turning_component {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o) (i j : Fin 3) :
    (tangentStrainJet d G H k l o u).1.1.2 1 i j=
      turningComponent i j (matrixVariation (tensorValue d G) o u.val) := by
  let π := turningComponent i j
  have eq (x) (mem : x∈actualLocus d G H k l) :
      (readCartesianState d G x).1.1.2 1 i j=(π ∘ tensorValue d G) x := by
    rw [actual_turning_entry pos inj mem]
    fin_cases i <;> fin_cases j <;> rfl
  rw [first_component_formula _ _ _ u ((π.analyticAt _).comp (tensor_value_analytic d G o)) eq,
    fderiv_comp _ π.differentiableAt (tensor_value_analytic d G o).differentiableAt,π.fderiv,
    ContinuousLinearMap.comp_apply,tensor_value_differential]

/-- At a stationary meridian field the corresponding first Cartesian variation
is exactly the zeroth-order tensor evaluated after the tangent operator. -/
theorem tangent_meridian_component {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o) (n : Fin 2)
    (fixed : stateField d G n o=0) (i j : Fin 3) :
    (tangentStrainJet d G H k l o u).1.1.2 (meridianAxis n) i j=
      matrixVariation (tensorValue d G) o (physicalOperator pos inj G H k l o n fixed u).val i j := by
  have af : AnalyticAt ℝ (stateStrain d G i j) o := scalar_poly_analytic _ _
  have av := state_field_analytic d G n o
  rw [first_component_formula _ _ _ u (lieReading_analytic af av) (fun x mem => (meridian_strain_is_cartesian pos inj mem n i j).symm),
    fixed_lie_derivative af av.differentiableAt fixed]; rfl

/-- Five zero samples force the entire first Cartesian jet to vanish at every
actual stationary mixed block. No division by the phase coefficient is used. -/
theorem invisible_first_cartesian_jet {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (mix : h≠0) (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    {w} (image : w∈LinearMap.range (tangentStrainJet d G H k l o)) (zero : jetSamples w=0) : w.1.1=0 := by
  obtain ⟨u,rfl⟩ := image
  let A := physicalOperator pos inj G H k l o 0 rf
  let B := physicalOperator pos inj G H k l o 1 zf
  let V := observedDifferential d G H k l o
  have flat : V u=0 := (tangent_jet_samples pos inj G H k l o u).trans zero
  have zA : V (A u)=0 := by rw [show V (A u)=_ from mixed_observed_radial pos inj mem block mix rf zf u,flat]; simp [responseGenerator]
  obtain ⟨bz,_,byz,bxz,_⟩ := mixed_observed_axial pos inj mem block mix rf zf u
  have mat (v) (x : V v 0=0) (y : V v 2=0) (z : V v 3=0) : matrixVariation (tensorValue d G) o v.val=0 :=
    physical_block_value_kernel pos inj mem v.property block mix x y z
  have m0 := mat u (congrFun flat 0) (congrFun flat 2) (congrFun flat 3)
  have mA := mat (A u) (congrFun zA 0) (congrFun zA 2) (congrFun zA 3)
  have mB := mat (B u) (bz.trans (congrFun flat 1)) byz bxz
  apply Prod.ext
  · exact (tangent_jet_value ..).trans m0
  · funext n i j
    fin_cases n
    · exact (tangent_meridian_component pos inj u 0 rf i j).trans (congrArg (fun N : Mat => N i j) mA)
    · exact (tangent_turning_component pos inj u i j).trans (by rw [m0,map_zero]; rfl)
    · exact (tangent_meridian_component pos inj u 1 zf i j).trans (congrArg (fun N : Mat => N i j) mB)

end
end Ericksen.Plane.CylinderModes
