import Ericksen.CylinderMarkedTangent
import Ericksen.RulerStateRecovery

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- Values and three ordered first derivatives. Iteration retains all lower orders. -/
abbrev MaterialJet (E : Type*) := E × (Fin 3 → E)

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Add one level of derivatives in the three chosen Cartesian directions. -/
def extendJet (D : Fin 3 → E → E) (f : E → F) (x : E) : MaterialJet F :=
  (f x,fun a => fderiv ℝ f x (D a x))

/-- Analytic ambient fields and observations produce analytic finite jets. -/
theorem extend_analytic [CompleteSpace F] (D : Fin 3 → E → E) (f : E → F) {x : E}
    (ad : ∀ a, AnalyticAt ℝ (D a) x) (af : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (extendJet D f) x :=
  af.prod (AnalyticAt.pi (fun a => lieReading_analytic af (ad a)))

/-- Jets agree on a neighborhood when the observations agree there. -/
theorem extend_congr (D : Fin 3 → E → E) {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    extendJet D f =ᶠ[𝓝 x] extendJet D g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [extendJet,hy.self_of_nhds,hy.fderiv_eq]

/-- Each ordered derivative commutes with pulling back by a map relating
the three fields near the base. Only first-order regularity of the map is required. -/
theorem extend_transport (D : Fin 3 → E → E) (B : Fin 3 → F → F) (M : E → F)
    {x : E} (patch : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ M y ∧ ∀ a,fderiv ℝ M y (D a y)=B a (M y))
    (f : F → L) (af : ∀ v,AnalyticAt ℝ f v) :
    extendJet D (f ∘ M) =ᶠ[𝓝 x] (extendJet B f) ∘ M := by
  filter_upwards [patch] with y hy
  refine Prod.ext ?_ ?_
  · rfl
  funext a
  simp [extendJet,fderiv_comp _ (af _).differentiableAt hy.1,hy.2]

/-- Evaluate a derivative of a scalar or vector jet observable along a
principal director whose three Cartesian components are v. -/
def jetDirectional (v : E → Local.V) (f : E → F) (j : MaterialJet E) : F :=
  fderiv ℝ f j.1 (∑ a,v j.1 a • j.2 a)

/-- Directional decoding adds exactly one jet level and is analytic at a jet
where the two lower-level functions are analytic. -/
theorem directional_analytic [CompleteSpace F] (v : E → V) (f : E → F) (j : MaterialJet E)
    (av : AnalyticAt ℝ v j.1) (af : AnalyticAt ℝ f j.1) :
    AnalyticAt ℝ (jetDirectional v f) j := by
  have coord (a : Fin 3) : AnalyticAt ℝ (fun t : MaterialJet E => v t.1 a) j :=
    (((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).analyticAt _).comp av).comp analyticAt_fst
  have tangent : AnalyticAt ℝ (fun t : MaterialJet E => ∑ a,v t.1 a • t.2 a) j :=
    Finset.univ.analyticAt_sum (fun a _ => (coord a).smul (((ContinuousLinearMap.proj a :
      (Fin 3 → E) →L[ℝ] E).analyticAt _).comp analyticAt_snd))
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp
    ((af.fderiv.comp analyticAt_fst).prod tangent)

/-- A directional decoder on the observed jet is the derivative of the
decoded field along the corresponding combination of physical directions. -/
theorem directional_chain (D : Fin 3 → L → L) (M : L → E) (v : E → V) (f : E → F) {x : L}
    (am : DifferentiableAt ℝ M x) (af : DifferentiableAt ℝ f (M x)) :
    jetDirectional v f (extendJet D M x)=
      fderiv ℝ (f ∘ M) x (∑ a,v (M x) a • D a x) := by
  rw [fderiv_comp _ af am,ContinuousLinearMap.comp_apply,map_sum]
  simp only [jetDirectional,extendJet,map_smul]

end
end Ericksen.Plane.CylinderModes
