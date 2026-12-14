import Ericksen.NormalizedMeridianBracket
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology

/-- Two all-time integral curves through the same mark agree. The field
need only be locally Lipschitz near the curve, here supplied by C¹. -/
theorem complete_curves_agree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (reg : ContDiff ℝ 1 V) (f g : ℝ → E)
    (vf : ∀ t, HasDerivAt f (V (f t)) t) (vg : ∀ t, HasDerivAt g (V (g t)) t)
    (base : f 0 = g 0) : f = g := by
  let S := {t | f t = g t}
  have closed : IsClosed S := isClosed_eq (continuous_iff_continuousAt.mpr fun t => (vf t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (vg t).continuousAt)
  have opened : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have eq : f t = g t := ht
    obtain ⟨C,U,hu,lip⟩ := (reg.contDiffAt (x := f t)).exists_lipschitzOnWith
    have fU : ∀ᶠ a in 𝓝 t, f a ∈ U := (vf t).continuousAt hu
    have gU : ∀ᶠ a in 𝓝 t, g a ∈ U := (vg t).continuousAt (eq ▸ hu)
    have fg : f =ᶠ[𝓝 t] g := ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => U) (t₀ := t)
      (Eventually.of_forall fun _ => lip)
      (fU.mono fun a ha => ⟨vf a,ha⟩)
      (gU.mono fun a ha => ⟨vg a,ha⟩) eq
    exact fg
  have all : S = univ := (show IsClopen S from ⟨closed,opened⟩).eq_univ ⟨0,base⟩
  exact funext fun t => show t ∈ S from all ▸ mem_univ t

/-- Every all-time ambient solution map continuous on the closure of
the image preserves it. The ODE and time-zero value are required only
for starts in the image, with no initial injectivity of Ξ. -/
theorem normalized_flow_preserves_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ξ : (Fin 2 → ℝ) → E) (V : E → E) (i : Fin 2) (reg : ContDiff ℝ 1 V)
    (smooth : DifferentiableOn ℝ Ξ {y | 0 < y 0})
    (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField i y) = V (Ξ y))
    (P : ℝ × E → E)
    (base : ∀ x ∈ Ξ '' {y | 0 < y 0}, P (0,x) = x)
    (ode : ∀ x ∈ Ξ '' {y | 0 < y 0}, ∀ t, HasDerivAt (fun s => P (s,x)) (V (P (t,x))) t)
    (cont : ∀ t, ContinuousOn (fun x => P (t,x)) (closure (Ξ '' {y | 0 < y 0}))) :
    ∀ t, MapsTo (fun x => P (t,x)) (closure (Ξ '' {y | 0 < y 0})) (closure (Ξ '' {y | 0 < y 0})) := by
  intro t
  apply MapsTo.closure_of_continuousOn _ (cont t)
  intro x hx
  obtain ⟨γ,start,inside,vel⟩ := normalized_image_integral_curve Ξ V i smooth push x hx
  have eq := complete_curves_agree V reg (fun s => P (s,x)) γ (ode x hx) vel ((base x hx).trans start.symm)
  change P (t,x) ∈ _
  rw [show P (t,x) = γ t from congrFun eq t]; exact inside t

end
end Ericksen.Plane
