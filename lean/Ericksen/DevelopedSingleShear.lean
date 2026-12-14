import Ericksen.LeafNormalComparison

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The three mixed Ricci equations and the diagonal normal comparison (E.2)
from both Euclidean metrics, under the two transverse independences obtained
in the initial reduction. No shear constant or lapse condition is needed. -/
theorem normal_equations_of_developments {u v Q : V → ℝ} {z : V} (F J : Chart) (mf : z∈F.source) (mj : z∈J.source)
    {d₁ d₂ d₃ : ℝ} (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z)
    (shift : pd 2 Q =ᶠ[𝓝 z] fun _=>0) (length : pd 2 v =ᶠ[𝓝 z] fun _=>0)
    (meters : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) :
    ∀ᶠ y in 𝓝 z,adaptedNormalEquations u v Q (d₂-d₃) (d₂*(1-d₃/d₁)/2) ((d₁-d₂)*d₂/(4*d₁)) y := by
  filter_upwards [paired_development_rows F J mf mj p₁ p₂ p₃ su sv sq shift meters,
    su.eventually (by norm_num),sv.eventually (by norm_num),sq.eventually (by norm_num),
    eventually_eventually_nhds.mpr length] with y rows ur vr qr vy
  exact normal_equations_from_rows ur vr qr p₁.ne' n₂₁ n₂₃ vy rows

/-- The last shear is zero at the original mark of the common developed
chart solely from its full metric forms, positive simple unit spectrum, and
Q_y=0. Neither the transport nor the curvature equations are inputs. -/
theorem one_shear_from_metrics {u v Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords)
    (su : ContDiffAt ℝ ∞ u F.base.coords) (sv : ContDiffAt ℝ ∞ v F.base.coords)
    (sq : ContDiffAt ℝ ∞ Q F.base.coords)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃) (n₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1) (shift : pd 2 Q =ᶠ[𝓝 F.base.coords] fun _=>0)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) :
    pd 1 Q F.base.coords=0 := by
  by_contra nz
  let z:=F.base.coords
  let g :=fun y=>Real.exp (v y)^4*pd 1 Q y
  have reg : ContDiffAt ℝ ∞ g z := (sv.exp.pow 4).mul (pd_smooth sq 1)
  have two {f : V → ℝ} (h : ContDiffAt ℝ ∞ f z) := h.of_le (by decide : (2 : WithTop ℕ∞)≤∞)
  have rows:=paired_development_rows F J F.hasBase (base ▸ J.hasBase) p₁ p₂ p₃ (two su) (two sv) (two sq) shift meters
  have laws : ∀ᶠ y in 𝓝 z,pd 1 g y=0 ∧ pd 0 g y=Q y*pd 2 g y := by
    filter_upwards [rows,(two sv).eventually (by norm_num),(two sq).eventually (by norm_num)] with y e a b
    exact measured_shear_transport n₂₃ n₂₁ a b e
  obtain ⟨nonzero,initial⟩:=one_twist_initial_reduction (two sv.exp) (two reg) (two sq) (Real.exp_pos _) nz shift
    (Filter.EventuallyEq.rfl (f:=g)) (laws.mono fun _ h=>h.1) (laws.mono fun _ h=>h.2)
  have length : pd 2 v =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [initial,(two sv).eventually (by norm_num)] with y h v'
    have eq : pd 2 (fun w=>Real.exp (v w)) y=Real.exp (v y)*pd 2 v y := by
      unfold pd;rw [(v'.differentiableAt (by decide)).hasFDerivAt.exp.fderiv];rfl
    exact (mul_eq_zero.mp (eq.symm.trans h.2)).resolve_left (Real.exp_ne_zero _)
  have normal:=normal_equations_of_developments F J F.hasBase (base ▸ J.hasBase) p₁ p₂ p₃ n₂₁ n₂₃
    (two su) (two sv) (two sq) shift length meters
  apply nonzero
  apply one_twist_chart_exclusion F J base su sv sq p₁ p₂ p₃ n₂₁ n₂₃ n₃₁ unit _ meters
  filter_upwards [shift,length,initial,normal] with _ a b c d using ⟨a,b,c.1,d⟩

/-- If the adapted metric data are smooth throughout a neighborhood, the
remaining shear vanishes throughout a neighborhood in the original chart. -/
theorem one_shear_zero_near {u v Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart) {z : V} (mf : z∈F.source) (mj : z∈J.source)
    (smooth : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ Q y)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃) (n₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1) (shift : pd 2 Q =ᶠ[𝓝 z] fun _=>0)
    (meters : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) :
    pd 1 Q =ᶠ[𝓝 z] fun _=>0 := by
  filter_upwards [smooth,F.openSource.mem_nhds mf,J.openSource.mem_nhds mj,
    eventually_eventually_nhds.mpr shift,eventually_eventually_nhds.mpr meters] with y sm f j sh m
  exact one_shear_from_metrics (F.rebase y f) (J.rebase y j) rfl sm.1 sm.2.1 sm.2.2
    p₁ p₂ p₃ n₂₁ n₂₃ n₃₁ unit sh m

end
end Ericksen.OneTwist
