import Ericksen.PhysicalCurveLifts

namespace Ericksen.Phase.KillingFlow
noncomputable section
open Filter Topology Local Frame

private theorem deriv_at_of_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (s : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  change DifferentiableAt ℝ (fun y => fderiv ℝ f y (1:ℝ)) x
  exact ((s.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

/-- Velocity and acceleration of a moving section followed for variable time
by a Euclidean Killing flow, at a common zero of section and time. -/
theorem based_act_jets (g : Generator 0) (Y : ℝ → V) (τ : ℝ → ℝ)
    (yb : Y 0=0) (tb : τ 0=0) (sy : ContDiffAt ℝ 2 Y 0) (st : ContDiffAt ℝ 2 τ 0) :
    let X:=fun r => act g (τ r) (Y r)
    deriv X 0=deriv Y 0+deriv τ 0 • g.translation ∧
    deriv (deriv X) 0=deriv (deriv Y) 0+deriv (deriv τ) 0 • g.translation+
      deriv τ 0 • g.rotation (deriv Y 0)+
      deriv τ 0 • g.rotation (deriv Y 0+deriv τ 0 • g.translation) := by
  let B:=liftGen g
  let J r:=evolution g (τ r)
  let Z (r : ℝ) : H:=(Y r,1)
  let U (r : ℝ) : H:=(deriv Y r,0)
  let W (r : ℝ):=U r+deriv τ r • B (Z r)
  let X r:=act g (τ r) (Y r)
  have dJ {r} (d : DifferentiableAt ℝ τ r) : HasDerivAt J (deriv τ r • (J r * B)) r :=
    (hasDerivAt_exp_smul_const B (τ r)).scomp r d.hasDerivAt
  have dZ {r} (d : DifferentiableAt ℝ Y r) : HasDerivAt Z (U r) r :=
    d.hasDerivAt.prodMk (hasDerivAt_const _ _)
  have df {r} (dy : DifferentiableAt ℝ Y r) (dt : DifferentiableAt ℝ τ r) :
      deriv X r=(J r (W r)).1 := by
    have der:=((ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt r ((dJ dt).clm_apply (dZ dy))).deriv
    change deriv X r=_ at der
    rw [der]
    change (deriv τ r • J r (B (Z r)) + J r (U r)).1=(J r (W r)).1
    simp only [W,map_add,map_smul]; rw [add_comm]
  have eq : deriv X =ᶠ[𝓝 0] fun r => (J r (W r)).1 := by
    filter_upwards [sy.eventually (by norm_num),st.eventually (by norm_num)] with r y t
    exact df (y.differentiableAt (by norm_num)) (t.differentiableAt (by norm_num))
  have dy:=sy.differentiableAt (by norm_num); have dt:=st.differentiableAt (by norm_num)
  have dU : HasDerivAt U (deriv (deriv Y) 0,0) 0 := (deriv_at_of_two sy).hasDerivAt.prodMk (hasDerivAt_const _ _)
  have dW:=dU.add ((deriv_at_of_two st).hasDerivAt.smul (B.hasFDerivAt.comp_hasDerivAt 0 (dZ dy)))
  have result:=eq.deriv_eq.trans (((ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 ((dJ dt).clm_apply dW)).deriv)
  have j0 : J 0=1:=by simp [J,tb,evolution_zero]
  have az (w : V) (a : ℝ) : B (w,a)=(g.rotation w+a • g.translation,0) := rfl
  dsimp only
  constructor
  · rw [show deriv X 0=_ from eq.self_of_nhds]
    change (J 0 (W 0)).1=_
    rw [j0]
    simp [W,U,Z,yb,az]
  · rw [show deriv (deriv X) 0=_ from result]
    simp [j0,W,U,Z,yb,az,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      Function.comp_def,add_comm,add_left_comm,add_assoc]

end
end Ericksen.Phase.KillingFlow
