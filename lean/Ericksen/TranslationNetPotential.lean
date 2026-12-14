import Ericksen.GlobalCoverSimilarities
import Ericksen.TranslationShear

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The unweighted coordinate entries of the metric dual of X. -/
def netAxisMomentum (L : Fin 3 → V → ℝ) (X : V → V) (j : Fin 3) (y : V) :=
  Real.exp (2*L j y)*X y j

/-- A developed translation has an exact dual on the original physical germ.
Its potential is the Euclidean linear height of the placement. -/
theorem translation_net_potential (c : Chart) (L : Fin 3 → V → ℝ) (X : V → V) (w t : V)
    (field : ∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y (X y)=t)
    (metric : ∀ᶠ y in 𝓝 c.base.coords,∀ u v,Tilt.derivativeMetric (placed c) y u v=netMetric L w y u v) :
    ∀ᶠ y in 𝓝 c.base.coords,∀ j,pd j (axisForm t ∘ placed c) y=w j*netAxisMomentum L X j y := by
  filter_upwards [field,metric,c.openSource.mem_nhds c.hasBase] with y h g mem
  intro j
  have reg : DifferentiableAt ℝ (placed c) y := (c.smooth.contDiffAt (c.openSource.mem_nhds mem)).differentiableAt (by decide : (1 : WithTop ℕ∞)≤∞)
  rw [pd,fderiv_comp y (axisForm t).differentiableAt reg,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,axisForm_apply,←h]
  simpa only [Tilt.derivativeMetric,net_metric_right_axis,netAxisMomentum,mul_assoc] using g (X y) (basisVector j)

/-- Pullback of a constant translation makes each weighted cross derivative
of the physical momentum equal to its transpose at the mark. -/
theorem translation_net_closed (c : Chart) (L : Fin 3 → V → ℝ) (X : V → V) (w t : V)
    (reg : ∀ j,DifferentiableAt ℝ (netAxisMomentum L X j) c.base.coords)
    (field : ∀ᶠ y in 𝓝 c.base.coords,fderiv ℝ (placed c) y (X y)=t)
    (metric : ∀ᶠ y in 𝓝 c.base.coords,∀ u v,Tilt.derivativeMetric (placed c) y u v=netMetric L w y u v)
    (i j : Fin 3) : w j*pd i (netAxisMomentum L X j) c.base.coords =
      w i*pd j (netAxisMomentum L X i) c.base.coords := by
  have grad:=translation_net_potential c L X w t field metric
  have row (a b : Fin 3) := pd_congr (grad.mono fun _ h=>h b) a
  have eq:=pd_commute (f:=axisForm t ∘ placed c) ((axisForm t).contDiff.contDiffAt.comp _ (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase))) i j
  rw [row i j,row j i] at eq
  simpa only [pd,fderiv_const_mul (reg _),ContinuousLinearMap.smul_apply,smul_eq_mul] using eq

/-- Off a diagonal the common rate equations remove the derivative of X.
The remaining momentum derivative measures the cross derivative of the log length. -/
theorem net_momentum_cross {L : Fin 3 → V → ℝ} {w y : V} {X : V → V} {γ : ℝ}
    (reg : ∀ j,DifferentiableAt ℝ (L j) y) (inj : Function.Injective w)
    (rate : netCommonRate L w X γ y) {i j : Fin 3} (ne : i≠j) :
    pd i (netAxisMomentum L X j) y=2*Real.exp (2*L j y)*X y j*pd i (L j) y := by
  have der:=(((reg j).hasFDerivAt.const_mul 2).exp.mul (hasFDerivAt_pi'.mp rate.1.hasFDerivAt j)).fderiv
  have zero:=net_common_mixed_zero inj rate ne
  change fderiv ℝ _ y (basisVector i)=_
  rw [show fderiv ℝ (netAxisMomentum L X j) y=_ from der]
  simp [pd,ContinuousLinearMap.smul_apply,smul_eq_mul] at zero ⊢
  rw [zero];ring

end
end Ericksen.OneTwist
