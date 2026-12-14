import Ericksen.PitchedExteriorReconstruction
import Ericksen.StableChartCapture

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E S E' S' X Y X' Y' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- A linear change of ambient and stable coordinates preserves the full
forward trapping and derivative clauses, with a C² decoder in the new chart. -/
theorem trapped_lift_change_coordinates (e : E ≃L[ℝ] E') (h : S ≃L[ℝ] S')
    {F : S → E} {R : E → E} {V : S → S} (lift : trappedRadialLift F R V) :
    trappedRadialLift (fun x=>e (F (h.symm x))) (fun x=>e (R (e.symm x))) (fun x=>h (V (h.symm x))) := by
  intro U hU
  obtain ⟨W,hW,q,reg,fix,left,flow⟩ := lift (h ⁻¹' U) ((h.continuous.tendsto' 0 0 (map_zero _)) hU)
  refine ⟨e.symm ⁻¹' W,(e.symm.continuous.tendsto' 0 0 (map_zero _)) hW,fun x=>h (q (e.symm x)),?_,by simp [fix],?_,?_⟩
  · exact h.contDiff.contDiffAt.comp _ ((by simpa using reg : ContDiffAt ℝ 2 q (e.symm 0)).comp _ e.symm.contDiff.contDiffAt)
  · filter_upwards [(h.symm.continuous.tendsto' 0 0 (map_zero _)).eventually left] with x hx
    simp [hx]
  · intro z stay ode
    have deriv (t : ℝ) (ht : t∈Ici 0) := e.symm.hasFDerivAt.comp_hasDerivWithinAt t (ode t ht)
    have inside := flow (e.symm ∘ z) stay (fun t ht=>by simpa using deriv t ht)
    intro t ht
    obtain ⟨mem,back,ds⟩ := inside t ht
    refine ⟨mem,?_,?_⟩
    · simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]
        using congrArg e back
    · simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
        h.hasFDerivAt.comp_hasDerivWithinAt t ds

/-- Independent linear coordinates on slow and fast space carry the resonant
normal velocity to the same normal form with its bilinear term transported. -/
theorem resonant_lift_change_coordinates (e : E ≃L[ℝ] E') (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    {F : X×Y → E} {R : E → E} (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u=>(-u.1,(-2:ℝ) • u.2+Q u.1 u.1))) :
    ∃ (F' : X'×Y' → E') (Q' : X' →L[ℝ] X' →L[ℝ] Y'),
      trappedRadialLift F' (fun x=>e (R (e.symm x))) (fun u=>(-u.1,(-2:ℝ) • u.2+Q' u.1 u.1)) := by
  let h := a.prod b
  let Q' := chartBilinear b.toContinuousLinearMap Q a.symm.toContinuousLinearMap a.symm.toContinuousLinearMap
  refine ⟨fun u=>e (F (h.symm u)),Q',?_⟩
  have law := trapped_lift_change_coordinates e h lift
  have changeV : (fun x : X'×Y'=>h (-(h.symm x).1,(-2:ℝ) • (h.symm x).2+Q (h.symm x).1 (h.symm x).1))=
      (fun u=>(-u.1,(-2:ℝ) • u.2+Q' u.1 u.1)) := by
    funext x; apply Prod.ext <;> simp [h,Q',ContinuousLinearEquiv.prod_symm]
  rwa [changeV] at law

end
end Ericksen.Plane.CylinderModes
