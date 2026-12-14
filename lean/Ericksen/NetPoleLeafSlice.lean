import Ericksen.NetPoleAffineChart
import Ericksen.PlaneCoframe
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Displacement in the two tangent principal-coordinate directions. The
third parameter is passive, so the construction works on a single fixed leaf. -/
def netSliceLinear (i j : Fin 3) : V →L[ℝ] V :=
  (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).smulRight (basisVector i)+
  (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).smulRight (basisVector j)

/-- The actual coordinate leaf through a given parameter mark. -/
def netSliceMap (z : V) (i j : Fin 3) (x : V) : V := z+netSliceLinear i j x

/-- The differential of the affine parameter inclusion is the same at every mark. -/
theorem net_slice_deriv (z : V) (i j : Fin 3) (x : V) :
    HasFDerivAt (netSliceMap z i j) (netSliceLinear i j) x :=
  (netSliceLinear i j).hasFDerivAt.const_add z

/-- Restriction of a physical scalar to the fixed leaf reads precisely its two
coordinate derivatives, and has zero derivative in the passive direction. -/
theorem net_slice_partials {q : V → ℝ} (z : V) (i j : Fin 3) (x : V)
    (dq : DifferentiableAt ℝ q (netSliceMap z i j x)) (a : Fin 3) :
    pd a (q ∘ netSliceMap z i j) x =
      ![pd i q (netSliceMap z i j x),pd j q (netSliceMap z i j x),0] a := by
  unfold pd
  rw [(dq.hasFDerivAt.comp x (net_slice_deriv z i j x)).fderiv]
  fin_cases a <;> simp [netSliceLinear,basisVector,ContinuousLinearMap.smulRight_apply]

/-- Smoothness on the physical chart pulls back to the fixed leaf. -/
theorem net_slice_smooth {q : V → ℝ} (z : V) (i j : Fin 3) (x : V)
    (reg : ContDiffAt ℝ ∞ q (netSliceMap z i j x)) :
    ContDiffAt ℝ ∞ (q ∘ netSliceMap z i j) x :=
  reg.comp x (contDiffAt_const.add (netSliceLinear i j).contDiff.contDiffAt)

/-- A scalar with both tangential coordinate derivatives zero on a physical
germ has its central value everywhere on a smaller fixed leaf patch. -/
theorem net_slice_constant (z : V) (i j : Fin 3) (q : V → ℝ)
    (hyp : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ q y ∧ pd i q y=0 ∧ pd j q y=0) :
    ∀ᶠ x in 𝓝 (0:V),q (netSliceMap z i j x)=q z := by
  let Y := netSliceMap z i j
  have zero : Y 0=z := by simp [Y,netSliceMap]
  have lim : Tendsto Y (𝓝 0) (𝓝 z) := zero ▸ (net_slice_deriv z i j 0).continuousAt.tendsto
  have law := lim.eventually hyp
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp law
  filter_upwards [Metric.ball_mem_nhds (0:V) hr] with x hx
  refine Eq.trans ?_ (congrArg q zero)
  apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (f:=q ∘ Y) (𝕜:=ℝ) (convex_ball ..).isPreconnected
    _ _ hx (Metric.mem_ball_self hr)
  · exact fun x h=>((sub h).1.comp x (net_slice_deriv z i j x).differentiableAt).differentiableWithinAt
  · intro v hv
    ext w; rw [←basis_sum w,map_sum]
    have slots (a : Fin 3) : fderiv ℝ (q ∘ Y) v (basisVector a)=0 := by
      have h:=net_slice_partials z i j v (sub hv).1 a
      rw [(sub hv).2.1,(sub hv).2.2] at h
      fin_cases a <;> exact h
    simp [map_smul,slots]

/-- Integrate a pair of physical coordinate components on the fixed leaf.
Only the two-dimensional cross-derivative identity is required. -/
theorem net_slice_primitive (z : V) (i j : Fin 3) (a b : V → ℝ)
    (hyp : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ b y ∧ pd i b y=pd j a y) :
    ∃ ψ : V → ℝ,∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ ψ x ∧
      HasFDerivAt ψ (axisForm ![a (netSliceMap z i j x),b (netSliceMap z i j x),0]) x := by
  let Y := netSliceMap z i j
  have zero : Y 0=z := by simp [Y,netSliceMap]
  have lim : Tendsto Y (𝓝 0) (𝓝 z) := zero ▸ (net_slice_deriv z i j 0).continuousAt.tendsto
  let X := fun x=> (![a (Y x),b (Y x),0] : V)
  apply coordinate_of_closed_vector X 0
  filter_upwards [lim.eventually hyp] with x h
  have smooth : ContDiffAt ℝ ∞ X x := by
    apply contDiffAt_pi.mpr; intro k; fin_cases k
    exact net_slice_smooth z i j x h.1
    exact net_slice_smooth z i j x h.2.1
    exact contDiffAt_const
  refine ⟨smooth,?_⟩
  have row (k m : Fin 3) : jac X x k m=pd m (fun y=>X y k) x :=
    (DFunLike.congr_fun (hasFDerivAt_pi'.mp (smooth.differentiableAt (by decide)).hasFDerivAt k).fderiv _).symm
  have a₀ : (fun x=>X x 0)=a ∘ Y := rfl
  have a₁ : (fun x=>X x 1)=b ∘ Y := rfl
  have a₂ : (fun x=>X x 2)=fun _=>0 := rfl
  have c₀ (m : Fin 3) : pd m (fun _ : V=> (0:ℝ)) x=0 := by simp [pd]
  ext k m; rw [Matrix.transpose_apply,row,row]
  fin_cases k <;> fin_cases m <;>
    simp [a₀,a₁,a₂,c₀,Y,net_slice_partials z i j x (h.1.differentiableAt (by decide)),
      net_slice_partials z i j x (h.2.1.differentiableAt (by decide)),h.2.2]
end
end Ericksen.OneTwist
