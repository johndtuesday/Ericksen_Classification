import Ericksen.ExteriorAxialBounds

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {D E X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An analytic trial curve agreeing with an ODE solution near one time
solves the equation throughout a connected open interval. Uniqueness
continues the original curve even if its analyticity is not supplied. -/
theorem trial_orbit_continuation [CompleteSpace E] {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {s : ℝ} (mem : s∈I) {F : E → E} (af : ∀ x,AnalyticAt ℝ F x)
    {f g : ℝ → E} (law : ∀ t∈I,HasDerivAt f (F (f t)) t) (trial : AnalyticOnNhd ℝ g I)
    (agree : f =ᶠ[𝓝 s] g) : EqOn f g I := by
  have patch : ∀ᶠ t in 𝓝 s,t∈I := op.mem_nhds mem
  have id : deriv g =ᶠ[𝓝 s] F ∘ g := by
    filter_upwards [patch,agree.eventuallyEq_nhds] with t ht eq
    exact eq.deriv_eq.symm.trans ((law t ht).deriv.trans (congrArg F eq.self_of_nhds))
  have extended := (show AnalyticOnNhd ℝ (deriv g) I from fun t ht => (trial t ht).deriv).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (F ∘ g) I from fun t ht => (af _).comp (trial t ht)) conn mem id
  have reg : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun x => (af x).contDiffAt
  exact connected_ode_agreement reg op conn mem agree.self_of_nhds law fun t ht => by
    have eq : deriv g t = F (g t) := extended ht
    rw [← eq]
    exact (trial t ht).differentiableAt.hasDerivAt

/-- Uniform continuation in the displaced labels by the analytic trial
equation, with only the actual first order axial equation as input. -/
theorem drift_ode_continuation [CompleteSpace E] {H : D → E} (ana : AnalyticAt ℝ H 0) {u : ℝ → D}
    (lim : Tendsto u atTop (𝓝 0)) (v : D) (k : ℝ) (z : ℝ → ℝ → E)
    {Z : E → E} (az : ∀ x,AnalyticAt ℝ Z x)
    (field : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • Z (z j r)) j)
    (germ : ∀ᶠ r in atTop,∀ᶠ t in 𝓝 0,z (k+r^2*t) r=H (u r+t • v)) :
    ∃ δ : ℝ,0<δ ∧ (∀ t∈Ioo (-δ) δ,AnalyticAt ℝ H (t • v)) ∧
      ∀ᶠ r in atTop,∀ t∈Ioo (-δ) δ,z (k+r^2*t) r=H (u r+t • v) ∧ AnalyticAt ℝ H (u r+t • v) := by
  obtain ⟨δ,dp,small,tail⟩ := drift_uniform_window lim v ana.eventually_analyticAt
  refine ⟨δ,dp,small,?_⟩
  filter_upwards [field,germ,tail,eventually_gt_atTop (0:ℝ)] with r law eq inChart pr
  have df (t : ℝ) : HasDerivAt (fun s => z (k+r^2*s) r) (r • Z (z (k+r^2*t) r)) t := by
    have clk : HasDerivAt (fun s : ℝ => k+r^2*s) (r^2) t := by
      simpa using (((hasDerivAt_id t).const_mul (r^2)).const_add k)
    simpa only [smul_smul,show r^2*r⁻¹=r by rw [pow_two,mul_assoc,mul_inv_cancel₀ pr.ne',mul_one]] using (law _).scomp t clk
  have drift (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => u r+s • v) t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have trial : AnalyticOnNhd ℝ (fun s : ℝ => H (u r+s • v)) (Ioo (-δ) δ) :=
    fun t ht => (inChart t ht).comp (f:=fun s : ℝ => u r+s • v) (drift t)
  have extn := trial_orbit_continuation isOpen_Ioo isPreconnected_Ioo (show (0:ℝ)∈Ioo (-δ) δ from ⟨neg_neg_of_pos dp,dp⟩)
    (F:=fun x => r • Z x) (fun x => analyticAt_const.smul (az x)) (fun t _ => df t) trial eq
  exact fun t ht => ⟨extn ht,inChart t ht⟩

/-- Isolation excludes the fast slope using the physical axial ODE. -/
theorem fast_slope_zero_of_axial_ode [CompleteSpace E] {H : X×Y → E} {o : E}
    (ana : AnalyticAt ℝ H 0) (mark : H 0=o) {U : Set (X×Y)} (nhd : U∈𝓝 0) (inj : InjOn H U)
    (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b v : Y) (k : ℝ) {z : ℝ → ℝ → E} {Z : E → E}
    (field : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • Z (z j r)) j)
    (az : ∀ x,AnalyticAt ℝ Z x) (iso : isolatedAxialLimits z Z o)
    (central : ∀ᶠ r in atTop,∀ᶠ j in 𝓝 k,z j r=H (stableExteriorRay Q a (b+j • v) r)) : v=0 := by
  let u := stableExteriorRay Q a (b+k • v)
  let w : X×Y := (0,v)
  have lim := stableExteriorRay_tendsto Q a (b+k • v)
  have germ : ∀ᶠ r in atTop,∀ᶠ t in 𝓝 0,z (k+r^2*t) r=H (u r+t • w) := by
    filter_upwards [central,eventually_gt_atTop (0:ℝ)] with r hr pos
    have clock : Tendsto (fun t : ℝ => k+r^2*t) (𝓝 0) (𝓝 k) := by
      simpa using (continuous_const.add (continuous_const.mul continuous_id)).tendsto (0:ℝ)
    filter_upwards [clock.eventually hr] with t ht
    simpa only [u,w,affine_exterior_drift Q a b v k t pos.ne'] using ht
  obtain ⟨δ,dp,small,tail⟩ := drift_ode_continuation ana lim w k z az field germ
  have limits := drift_stationary_limits lim w k (fun x => (az x).continuousAt) field small tail
  have eq := drift_zero_of_isolated_limits ana.continuousAt mark nhd inj iso w dp fun t ht =>
    ⟨drift_moving_limit (limits t ht).1,(limits t ht).2⟩
  exact congrArg Prod.snd eq

end
end Ericksen.Plane.CylinderModes
