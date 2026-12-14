import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Ericksen.AppendixJ
open Filter
open scoped Topology

variable {B N : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]

/-- Solve the pivot equations for the normal slots, allowing the entire base
(in particular the mixing angle) to move. The derivative is supplied as the
base block plus an invertible normal block. Both local implications hold. -/
theorem implicit_normal_graph (rows : B × N → N) (p : B × N) (atCenter : rows p = 0)
    (base : B →L[ℂ] N) (pivot : N ≃L[ℂ] N)
    (deriv : HasStrictFDerivAt rows
      (base.comp (ContinuousLinearMap.fst ℂ B N) +
        (pivot : N →L[ℂ] N).comp (ContinuousLinearMap.snd ℂ B N)) p) :
    ∃ g : B → N, g p.1 = p.2 ∧ ContinuousAt g p.1 ∧
      (∀ᶠ b in 𝓝 p.1, rows (b,g b) = 0) ∧
      ∀ᶠ z in 𝓝 p, rows z = 0 → z.2 = g z.1 := by
  let chart (z : B × N) := (z.1, rows z)
  let jac := (ContinuousLinearEquiv.refl ℂ B).skewProd pivot base
  have hj : HasStrictFDerivAt chart (jac : B × N →L[ℂ] B × N) p := by
    convert hasStrictFDerivAt_fst.prodMk deriv using 1
    ext z <;> simp [jac, ContinuousLinearEquiv.skewProd_apply, add_comm]
  let inv := hj.localInverse chart jac p
  have cp : chart p = (p.1,0) := Prod.ext rfl atCenter
  have center : inv (p.1,0) = p := cp ▸ hj.localInverse_apply_image
  have embed : ContinuousAt (fun b : B => (b,(0 : N))) p.1 := continuousAt_id.prodMk continuousAt_const
  have ri : ∀ᶠ b in 𝓝 p.1, chart (inv (b,0)) = (b,0) :=
    embed.tendsto.eventually (cp ▸ hj.eventually_right_inverse)
  have cont : ContinuousAt inv (p.1,0) := cp ▸ hj.localInverse_continuousAt
  have composite : ContinuousAt (fun b : B => inv (b,0)) p.1 := cont.tendsto.comp embed.tendsto
  refine ⟨fun b => (inv (b,0)).2, congrArg Prod.snd center, composite.snd, ?_, ?_⟩
  · filter_upwards [ri] with b hb
    have h₁ : (inv (b,0)).1 = b := congrArg Prod.fst hb
    have h₂ : rows (inv (b,0)) = 0 := congrArg Prod.snd hb
    have point : inv (b,0) = (b,(inv (b,0)).2) := Prod.ext h₁ rfl
    exact (congrArg rows point).symm.trans h₂
  · filter_upwards [hj.eventually_left_inverse] with z hz hrow
    change inv (z.1, rows z) = z at hz
    simpa [hrow] using (congrArg Prod.snd hz).symm

omit [NormedSpace ℂ B] [CompleteSpace B] [NormedSpace ℂ N] [CompleteSpace N] in
/-- Isolation in base coordinates pulls back to isolation of the actual cut
in the ambient coordinates, even on a singular component of the section. -/
theorem ambient_isolation_from_graph (S : Set (B × N)) (p : B × N) (g : B → N)
    (atCenter : g p.1 = p.2)
    (graph : ∀ᶠ z in 𝓝 p, z ∈ S → z.2 = g z.1)
    (isolated : ∀ᶠ b in 𝓝 p.1, (b,g b) ∈ S → b = p.1) :
    ∀ᶠ z in 𝓝 p, z ∈ S → z = p := by
  filter_upwards [graph, continuous_fst.continuousAt.tendsto.eventually isolated] with z hz hb mem
  have normal := hz mem
  have base := hb (by simpa [← normal] using mem)
  exact Prod.ext base (normal.trans ((congrArg g base).trans atCenter))

end Ericksen.AppendixJ
