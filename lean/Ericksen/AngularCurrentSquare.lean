import Ericksen.CartesianArcRigidity

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- On a connected open real domain, an analytic function locally
equal to the square of a differentiable current stays nonnegative if the
current derivative agrees locally with an analytic function on the domain. -/
theorem continued_current_square_nonnegative {U : Set ℝ} (op : IsOpen U) (conn : IsPreconnected U)
    {u : ℝ} (hu : u∈U) {S F J : ℝ → ℝ} (aS : AnalyticOnNhd ℝ S U) (aF : AnalyticOnNhd ℝ F U)
    (square : S =ᶠ[𝓝 u] fun t => (J t)^2) (current : ∀ᶠ t in 𝓝 u,HasDerivAt J (F t) t) :
    ∀ t ∈ U,0≤S t := by
  have sq : (fun t => (deriv S t)^2) =ᶠ[𝓝 u] fun t => 4*S t*(F t)^2 := by
    filter_upwards [square,square.deriv,current] with t h dh j
    rw [h,dh,(j.pow 2).deriv]; ring
  have left : AnalyticOnNhd ℝ (fun t => (deriv S t)^2) U := fun t ht => (aS t ht).deriv.pow 2
  have right : AnalyticOnNhd ℝ (fun t => 4*S t*(F t)^2) U := fun t ht => (analyticAt_const.mul (aS t ht)).mul ((aF t ht).pow 2)
  have eq := left.eqOn_of_preconnected_of_eventuallyEq right conn hu sq
  intro t ht
  by_contra! bad
  have z : F =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [op.mem_nhds ht,(aS t ht).continuousAt.eventually (gt_mem_nhds bad)] with v hv neg
    by_contra! nz
    have id := eq hv
    change (deriv S v)^2=4*S v*(F v)^2 at id
    exact not_lt_of_ge (sq_nonneg _) (id.trans_lt (mul_neg_of_neg_of_pos (by linarith only [neg]) (sq_pos_of_ne_zero nz)))
  have zeros := aF.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℝ)) (fun _ _ => analyticAt_const) conn ht z
  obtain ⟨c,constant⟩ := op.exists_is_const_of_deriv_eq_zero conn
    (fun v hv => (aS v hv).differentiableAt.differentiableWithinAt) (fun v hv => by
      have h := eq hv; change (deriv S v)^2=4*S v*(F v)^2 at h
      simpa only [zeros hv,zero_pow (by decide : 2≠0),mul_zero,sq_eq_zero_iff] using h)
  have base := square.self_of_nhds
  rw [constant u hu] at base
  rw [constant t ht,base] at bad
  exact not_lt_of_ge (sq_nonneg _) bad

/-- Squared target cylindrical radius of a Cartesian angular reading. -/
def arcRadiusSq (X : ℝ → V) (t : ℝ) := (X t 0)^2+(X t 1)^2

/-- Signed angular momentum of the Cartesian meridian multiplied by
the spherical latitude weight. This reading uses no branch of longitude. -/
def arcCurrent (X : ℝ → V) (t : ℝ) :=
  (1-t^2)*(X t 0*arcVelocity X t 1-X t 1*arcVelocity X t 0)

/-- The squared angular current reconstructed from radial and axial
readings and the measured trace, angular rate and Euler drift. -/
def arcCurrentSquare (T k η : ℝ) (H Z : ℝ → ℝ) (t : ℝ) :=
  let w := 1-t^2
  H t*(w*T-w*(H t+(Z t)^2+η^2*k^2*H t)-k^2*H t)-
    w^2*((deriv H t)^2/4+H t*(deriv Z t)^2)

/-- Radius, height and their derivatives determine the square of the
physical angular current and its signed volume identity near one mark. -/
theorem physical_arc_current_square {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u))
    {H Z : ℝ → ℝ}
    (hr : H =ᶠ[𝓝 u] arcRadiusSq (placed m.frame.chart ∘ cartesianMeridian))
    (hz : Z =ᶠ[𝓝 u] fun t => placed m.frame.chart (cartesianMeridian t) 2) :
    let X := placed m.frame.chart ∘ cartesianMeridian
    ∀ᶠ t in 𝓝 u,arcCurrentSquare (diagonal d).trace k m.drift H Z t=(arcCurrent X t)^2 ∧
      k*(H t*deriv Z t-Z t*deriv H t/2)=1 := by
  intro X
  have law := physical_cartesian_arc_equations hu m (X:=X) Filter.EventuallyEq.rfl
  have lim := (cartesian_meridian_derivative hu).continuousAt.tendsto
  rw [show cartesianMeridian u=m.frame.chart.base.coords from m.mark.symm] at lim
  filter_upwards [law,isOpen_Ioo.mem_nhds hu,lim.eventually (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase),
    hr,hz,hr.deriv,hz.deriv] with t localLaw ht src er ez dr dz
  have dx : DifferentiableAt ℝ X t := ((m.frame.chart.smooth.contDiffAt
    (m.frame.chart.openSource.mem_nhds src)).differentiableAt (by simp)).comp t (cartesian_meridian_derivative ht).differentiableAt
  have comp (i : Fin 3) : HasDerivAt (fun v => X v i) (arcVelocity X t i) t := (differentiableAt_pi.mp dx i).hasDerivAt
  have r' := ((comp 0).pow 2).add ((comp 1).pow 2)
  have der : deriv H t=2*X t 0*arcVelocity X t 0+2*X t 1*arcVelocity X t 1 := by
    rw [dr]; simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using r'.deriv
  change deriv Z t=arcVelocity X t 2 at dz
  change H t=arcRadiusSq X t at er
  change Z t=X t 2 at ez
  obtain ⟨tr,vol⟩ := localLaw
  simp only [arcTrace,arcVolume,axis_rotation_field,dot,cross_apply,Fin.sum_univ_three,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,mul_zero,add_zero] at tr vol
  rw [er,ez]
  constructor
  · unfold arcCurrentSquare arcCurrent
    rw [er,ez,der,dz]; unfold arcRadiusSq
    linear_combination -((X t 0)^2+(X t 1)^2)*tr
  · rw [der,dz]; unfold arcRadiusSq; linear_combination vol

end
end Ericksen.Plane
