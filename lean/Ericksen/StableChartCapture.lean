import Ericksen.TrappedRadialLift

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The spectral splitting, analyticity and exact chart invariance imply capture.
The trapping hypothesis alone suffices for the whole lifted trajectory. -/
theorem stable_chart_trapped_lift (A : E →L[ℝ] E) [CompleteSpace (fullRadialDomain A)]
    (split : radialSplit A) {R : E → E} (field : HasStrictFDerivAt R A 0) (zero : R 0=0)
    {F : stableDomain A → E} (ana : AnalyticAt ℝ F 0) (mark : F 0=0)
    (tan : ∀ v : stableDomain A,fderiv ℝ F 0 v=v.1.val+v.2.val) (V : stableDomain A → stableDomain A)
    (law : ∀ᶠ u in 𝓝 0, fderiv ℝ F u (V u)=R (F u)) : trappedRadialLift F R V := by
  let Φ := extendedStableChart A F
  let L := radialCoordinatesEquiv A split
  have fix : Φ 0=0 := by simp [Φ,extendedStableChart,mark]
  have lin := extendedStableChart_derivative A split ana tan
  have smooth : ContDiffAt ℝ 2 Φ 0 := by
    let pr := ContinuousLinearMap.snd ℝ (stableDomain A) (growingSpace A)
    exact (ana.contDiffAt.comp (0:fullRadialDomain A) contDiffAt_fst).add
      (((growingSpace A).subtypeL.comp pr).contDiff.contDiffAt)
  obtain ⟨ψ,inv⟩ := radial_inverse_exists L smooth fix lin.hasFDerivAt
  have atSlice (x : stableDomain A) : Φ (x,0)=F x := by simp [Φ,extendedStableChart]
  have reg := ana.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  have slice := pulledRadialField_on_slice inv mark reg atSlice law
  have pd := pulledRadialField_linearization inv fix zero lin field
  have control := growing_slice_estimate pd (packed_growing_rate A split)
    (slice.mono fun x hx => congrArg Prod.snd hx) (by norm_num : (0:ℝ)<1/4)
  exact trapped_lift_of_transverse_control inv atSlice slice control

omit [CompleteSpace E] in
/-- Capture at the initial time under the archived neighborhood quantifiers.
The trajectory need only remain in the chosen neighborhood for positive log time. -/
theorem trappedRadialLift_capture {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {F : S → E} {R : E → E} {V : S → S} (h : trappedRadialLift F R V) :
    ∀ U∈𝓝 (0:S), ∃ W∈𝓝 (0:E), ∀ z : ℝ → E, (∀ t∈Ici (0:ℝ), z t∈W) →
      (∀ t∈Ici (0:ℝ),HasDerivWithinAt z (R (z t)) (Ici 0) t) → ∃ u∈U,F u=z 0 := by
  intro U hu
  obtain ⟨W,hw,q,_,_,_,lift⟩ := h U hu
  refine ⟨W,hw,?_⟩
  intro z stay ode
  have at0 := lift z stay ode 0 (Set.mem_Ici.mpr le_rfl)
  exact ⟨q (z 0),at0.1,at0.2.1⟩

set_option maxHeartbeats 3000000 in
/-- Free radial field of the actual stationary mixed cylinder, in any containing chart. -/
theorem physical_trapped_stable_chart {d : Local.V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o) :
    let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    let R := chartField C (stateField d G 0)
    ∃ (F : stableDomain A → idealTangent (actualLocus d G H k l) o)
      (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A),
      AnalyticAt ℝ F 0 ∧ F 0=0 ∧
      (∀ u : stableDomain A,fderiv ℝ F 0 u=u.1.val+u.2.val) ∧
      (∀ᶠ u in 𝓝 0, fderiv ℝ F u (normalVelocity A Q u)=R (F u)) ∧
      trappedRadialLift F R (normalVelocity A Q) := by
  intro A R
  obtain ⟨F,Q,ana,mark,tan,eq⟩ := physical_analytic_stable_chart pos inj mem block mix rf zf C
  have law : ∀ᶠ u in 𝓝 0, fderiv ℝ F u (normalVelocity A Q u)=R (F u) := by simpa only [normalVelocity_formula] using eq
  have split : radialSplit A := fun u => (physical_mixed_tangent_modes pos inj mem block mix rf zf u).2.2
  obtain ⟨ar,stationary,der,_⟩ := physical_chart_field_laws pos inj C 0 rf
  have field : HasStrictFDerivAt R A 0 := (ContinuousLinearMap.ext der : fderiv ℝ R 0=A) ▸ ar.hasStrictFDerivAt
  exact ⟨F,Q,ana,mark,tan,law,stable_chart_trapped_lift A split field stationary ana mark tan _ law⟩
end
end Ericksen.Plane.CylinderModes
