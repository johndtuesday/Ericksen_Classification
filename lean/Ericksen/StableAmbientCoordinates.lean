import Ericksen.StableRadialQuadratic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

abbrev growingSpace (A : EndR) := LinearMap.ker (A.toLinearMap-LinearMap.id)
abbrev fullRadialDomain (A : EndR) := stableDomain A × growingSpace A

def slowRange (A : EndR) (split : radialSplit A) : E →L[ℝ] slowSpace A :=
  (slowPart A).codRestrict _ fun u => by
    change A (slowPart A u)+slowPart A u=0
    rw [(radial_parts_resolve A split u).2.2.1]; module

def growingRange (A : EndR) (split : radialSplit A) : E →L[ℝ] growingSpace A :=
  (growingPart A).codRestrict _ fun u => by
    change A (growingPart A u)-growingPart A u=0
    rw [(radial_parts_resolve A split u).2.2.2,sub_self]

def radialUnpack (A : EndR) (split : radialSplit A) : E →L[ℝ] fullRadialDomain A :=
  ((slowRange A split).prod (fastRange A split)).prod (growingRange A split)

def radialPack (A : EndR) : fullRadialDomain A →L[ℝ] E :=
  (slowInput A+fastInput A).comp (ContinuousLinearMap.fst ℝ _ _)+(growingSpace A).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)

theorem radialUnpack_pack (A : EndR) (split : radialSplit A) (v : fullRadialDomain A) :
    radialUnpack A split (radialPack A v)=v := by
  obtain ⟨x,y⟩ := stable_input_rates A v.1
  have z : A v.2.val=v.2.val := sub_eq_zero.mp v.2.property
  obtain ⟨fast,slow,grow⟩ := radial_parts_on_split A y x z
  have eq : radialPack A v=fastInput A v.1+slowInput A v.1+v.2.val := by change slowInput A v.1+fastInput A v.1+v.2.val=_; rw [add_comm (slowInput A v.1)]
  apply Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_)
  · change slowPart A (radialPack A v)=_; rw [eq]; exact slow
  · change fastPart A (radialPack A v)=_; rw [eq]; exact fast
  · change growingPart A (radialPack A v)=_; rw [eq]; exact grow

theorem radialPack_unpack (A : EndR) (split : radialSplit A) (u : E) :
    radialPack A (radialUnpack A split u)=u := by
  change slowPart A u+fastPart A u+growingPart A u=u
  rw [add_comm (slowPart A u)]; exact (radial_parts_resolve A split u).1.symm

def radialCoordinatesEquiv (A : EndR) (split : radialSplit A) : fullRadialDomain A ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (radialPack A) (radialUnpack A split) (radialUnpack_pack A split) (radialPack_unpack A split)

def extendedStableChart (A : EndR) (F : stableDomain A → E) (u : fullRadialDomain A) := F u.1+u.2.val

theorem extendedStableChart_derivative (A : EndR) (split : radialSplit A) {F : stableDomain A → E}
    (ana : AnalyticAt ℝ F 0) (tangent : ∀ v : stableDomain A, fderiv ℝ F 0 v=v.1.val+v.2.val) :
    HasStrictFDerivAt (extendedStableChart A F) (radialCoordinatesEquiv A split).toContinuousLinearMap 0 := by
  let f := ContinuousLinearMap.fst ℝ (stableDomain A) (growingSpace A)
  let z := (growingSpace A).subtypeL.comp (ContinuousLinearMap.snd ℝ (stableDomain A) (growingSpace A))
  have t : fderiv ℝ F 0=slowInput A+fastInput A := ContinuousLinearMap.ext tangent
  have h := (ana.hasStrictFDerivAt.comp (0 : fullRadialDomain A) (f.hasStrictFDerivAt (x:=0))).add (z.hasStrictFDerivAt (x:=0))
  rw [t] at h
  exact h

/-- Adding the growing displacement gives actual local coordinates around the cylinder.
In particular the parametrization is injective on a neighborhood of its stable origin. -/
theorem extendedStable_local_coordinates (A : EndR) [CompleteSpace (fullRadialDomain A)] (split : radialSplit A)
    {F : stableDomain A → E} (ana : AnalyticAt ℝ F 0) (mark : F 0=0)
    (tangent : ∀ v : stableDomain A, fderiv ℝ F 0 v=v.1.val+v.2.val) :
    ∃ e : PartialHomeomorph (fullRadialDomain A) E, 0∈e.source ∧ 0∈e.target ∧
      (∀ u,e u=extendedStableChart A F u) ∧ ∃ U∈𝓝 (0:stableDomain A),Set.InjOn F U := by
  let Φ := extendedStableChart A F
  let eqv := radialCoordinatesEquiv A split
  have hd := extendedStableChart_derivative A split ana tangent
  let e := hd.toPartialHomeomorph Φ
  have src : 0∈e.source := hd.mem_toPartialHomeomorph_source
  have org : Φ 0=0 := by simp [Φ,extendedStableChart,mark]
  have target := hd.image_mem_toPartialHomeomorph_target
  refine ⟨e,src,org ▸ target,fun _ => rfl, (fun v : stableDomain A => (v,(0:growingSpace A))) ⁻¹' e.source,?_,?_⟩
  · exact (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds src)
  · intro u hu v hv same
    have lifted : e (u,0)=e (v,0) := by change F u+0=F v+0; rw [same]
    exact congrArg Prod.fst (e.injOn hu hv lifted)
end
end Ericksen.Plane.CylinderModes
