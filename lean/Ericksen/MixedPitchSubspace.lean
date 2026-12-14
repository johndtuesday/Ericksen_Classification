import Ericksen.UniformSignedSourceBand
import Ericksen.VerifiedMixedCylinderModes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility
local notation "E₂₀" => (AugmentedIndex → ℝ)
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Include ordinary normalized variations by setting both pitch coordinates to zero. -/
def pureCoreInclusion : E₂₀ →L[ℝ] E₂₂ :=
  ContinuousLinearMap.pi (Sum.elim (fun i=>ContinuousLinearMap.proj i) (fun _=>0))

/-- The continuous linear inclusion gives exactly the archived zero-pitch extension. -/
theorem pure_core_inclusion_apply (x : E₂₀) : pureCoreInclusion x=Sum.elim x (fun _=>0) := by
  funext i; cases i <;> rfl

/-- The actual unpitched ideal tangent embeds in the larger actual ideal
tangent. This inclusion does not assume that taking the tangent commutes
with taking the zero-pitch fiber. -/
theorem pure_tangent_in_pitched {d : V} {G H k l : ℝ} {v : E₂₀}
    (u : idealTangent (actualLocus d G H k l) v) :
    pureCoreInclusion u.val∈idealTangent (screwLocus d G H k l) (pureCoreInclusion v) := by
  have maps : Tendsto pureCoreInclusion (𝓝[actualLocus d G H k l] v)
      (𝓝[screwLocus d G H k l] (pureCoreInclusion v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨pureCoreInclusion.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [pure_core_inclusion_apply]; exact (actual_zero_pitch_iff x).mpr hx
  simpa only [pureCoreInclusion.fderiv] using
    map_ideal_tangent u.property _ (pureCoreInclusion.analyticAt v) maps

/-- The zero-pitch inclusion intertwines the two ambient derivatives.
It applies to radial and axial fields before restricting either tangent. -/
theorem pure_core_derivative_intertwines (d : V) (G : ℝ) (b : Fin 2) (v w : E₂₀) :
    fderiv ℝ (screwStateField d G b) (pureCoreInclusion v) (pureCoreInclusion w)=
      pureCoreInclusion (fderiv ℝ (stateField d G b) v w) := by
  have eq : screwStateField d G b ∘ pureCoreInclusion=pureCoreInclusion ∘ stateField d G b := by
    funext x i; cases i with
    | inl a => rfl
    | inr a => by_cases h : b=0 <;> simp [Function.comp_def,screwStateField,pureCoreInclusion,h]
  have e := congrArg (fun F : E₂₀ → E₂₂=>fderiv ℝ F v) eq
  dsimp only at e
  rw [fderiv_comp _ (screw_state_field_analytic d G b _).differentiableAt pureCoreInclusion.differentiableAt,
      fderiv_comp _ pureCoreInclusion.differentiableAt (state_field_analytic d G b v).differentiableAt,
      pureCoreInclusion.fderiv,pureCoreInclusion.fderiv] at e
  exact DFunLike.congr_fun e w

/-- The ambient pitched radial action already satisfies the required
cubic on every genuine unpitched tangent direction at a stationary
mixed cylinder. Its embedding preserves both pitches and all old entries. -/
theorem mixed_cubic_on_pure_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (shape : cylindricalMatrix d G v=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 v=0) (zf : stateField d G 1 v=0)
    (u : idealTangent (actualLocus d G H k l) v) :
    let D := fderiv ℝ (screwStateField d G 0) (pureCoreInclusion v)
    let w := pureCoreInclusion u.val
    D (D (D w))=(-2:ℝ) • D (D w)+D w+(2:ℝ) • w := by
  intro D w
  let A := physicalOperator pos inj G H k l v 0 rf
  have split : radialSplit A.toContinuousLinearMap := fun x=>
    (physical_mixed_tangent_modes pos inj mem shape mix rf zf x).2.2
  have cubic := congrArg (fun ξ=>pureCoreInclusion ξ.val) ((radial_split_iff_cubic A.toContinuousLinearMap).mp split u)
  have pass (ξ : idealTangent (actualLocus d G H k l) v) : D (pureCoreInclusion ξ.val)=pureCoreInclusion (A ξ).val :=
    pure_core_derivative_intertwines d G 0 v ξ.val
  unfold w
  simp only [pass]
  simpa only [Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul] using cubic

end
end Ericksen.Plane.CylinderModes
