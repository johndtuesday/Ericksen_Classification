import Ericksen.DirectionalShearLaws
namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A spatially constant reading has spatially constant transverse or
time derivatives in the same direction, on a possibly smaller neighborhood. -/
theorem zero_partial_jet {a : V → ℝ} {z : V} {i : Fin 3} (j : Fin 3)
    (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y) (zero : pd i a =ᶠ[𝓝 z] fun _=>0) :
    pd i (pd j a) =ᶠ[𝓝 z] fun _=>0 := by
  filter_upwards [sm,eventually_eventually_nhds.mpr zero] with y s h
  rw [pd_commute s i j]
  simpa [pd] using pd_congr h j

/-- A frozen derivative fixes the field and any specified first derivative
along the line, including the time derivative when j=0. -/
theorem fixed_reading_jet {a : V → ℝ} {z : V} {i : Fin 3} (j : Fin 3)
    (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y) (zero : pd i a =ᶠ[𝓝 z] fun _=>0) :
    (a ∘ fixedLeafLine z i) =ᶠ[𝓝 0] (fun _=>a z) ∧
    ((pd j a) ∘ fixedLeafLine z i) =ᶠ[𝓝 0] (fun _=>pd j a z) :=
  ⟨fixed_leaf_line_constant i (sm.mono fun _ s=>s.differentiableAt (by decide)) zero,
    fixed_leaf_line_constant i (sm.mono fun _ s=>(pd_smooth s j).differentiableAt (by decide)) (zero_partial_jet j sm zero)⟩

/-- The first and second length jets hold along an interval of the
fixed line with its original parameter and origin. -/
theorem fixed_length_interval_jet {b : V → ℝ} {z : V} (i : Fin 3)
    (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ b y) :
    let ray:=fixedLeafLine z i
    let L:=fun t=>Real.exp (b (ray t))
    ∀ᶠ t in 𝓝 0,DifferentiableAt ℝ L t ∧ deriv L t=L t*pd i b (ray t) ∧
      deriv (deriv L) t=L t*(pd i (pd i b) (ray t)+(pd i b (ray t))^2) := by
  intro ray L
  obtain ⟨pt,dr,_⟩:=fixed_leaf_line_calculus z i
  have lim : Tendsto ray (𝓝 0) (𝓝 z) := by simpa only [pt] using (dr 0).continuousAt.tendsto
  have data:=lim.eventually sm
  have first : ∀ᶠ t in 𝓝 0,HasDerivAt L (L t*pd i b (ray t)) t :=
    data.mono fun t s=>(fixed_leaf_line_derivative z i (s.differentiableAt (by decide))).exp
  have eq:=first.mono fun _ h=>h.deriv
  filter_upwards [first,eventually_eventually_nhds.mpr eq,data] with t h loc s
  have sec:=h.mul (fixed_leaf_line_derivative (b:=pd i b) z i ((pd_smooth s i).differentiableAt (by decide)))
  have out : HasDerivAt (deriv L) _ t:=sec.congr_of_eventuallyEq loc
  refine ⟨h.differentiableAt,h.deriv,?_⟩
  rw [out.deriv];dsimp only [Function.comp_apply];ring

/-- If a shift is independent of direction i, differentiating its
cross weight in that direction reads just four times the log-length rate. -/
theorem shift_weight_partial {a S : V → ℝ} {z : V} {i : Fin 3} (j : Fin 3)
    (sa : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y) (ss : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ S y)
    (zero : pd i S =ᶠ[𝓝 z] fun _=>0) :
    ∀ᶠ y in 𝓝 z,pd i (crossWeight a S j) y=4*crossWeight a S j y*pd i a y := by
  filter_upwards [sa,ss,zero_partial_jet j ss zero] with y h s e
  rw [show pd i (crossWeight a S j) y=_ from leaf_power_shear_partial (h.differentiableAt (by decide)) (s.of_le (by decide)) i j,e]
  unfold crossWeight;ring

/-- Smooth log lengths and shifts give smooth weighted shears. -/
theorem cross_weight_smooth {a S : V → ℝ} {y : V} (j : Fin 3) (sa : ContDiffAt ℝ ∞ a y)
    (ss : ContDiffAt ℝ ∞ S y) : ContDiffAt ℝ ∞ (crossWeight a S j) y :=
  (sa.exp.pow 4).mul (pd_smooth ss j)
end
end Ericksen.OneTwist
