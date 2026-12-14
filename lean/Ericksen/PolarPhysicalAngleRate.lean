import Ericksen.PolarQuantitativeRigidity
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A common relative-radius cap for both transverse lines on the whole
selected side. Each line has a single unit limit. Both the gradient and the
angle error are bounded with the same constant on all heights and all sheets. -/
def PoleQuantitativeAngles {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (i : Fin 3) : Prop :=
  ∃ b C : ℝ,0≤C ∧ ∀ j,j≠i → ∃ v : ℂ,‖v‖=1 ∧ ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,p 0-Real.log |h|<b →
    let ρ₂:=Real.exp (2*(p 0-Real.log |h|))
    ‖fderiv ℝ (poleFixedAngle g h j) p‖≤C*ρ₂ ∧ ‖poleFixedAngle g h j p-v‖≤C/2*ρ₂

/-- At signed unit height, the two physical estimates imply both the
quantitative rate and an integrated limit for each transverse label. -/
theorem pole_unit_quantitative_limits {d c q U w S e i} (g : DevelopedPolarFamily d c q U w S)
    (pole : e=0 ∨ e=Real.pi) (est : PoleLogAngleEstimate g (Real.cos e) i) (decay : PoleSlabGradientDecay g e i) :
    ∃ b C : ℝ,0≤C ∧ ∀ j,j≠i → ∃ v : ℂ,‖v‖=1 ∧ ∀ p : P,p 0<b →
      ‖fderiv ℝ (poleFixedAngle g (Real.cos e) j) p‖≤C*Real.exp (2*p 0) ∧
      ‖poleFixedAngle g (Real.cos e) j p-v‖≤C/2*Real.exp (2*p 0) := by
  obtain ⟨a,K,pk,data⟩:=est
  obtain ⟨s,tiny⟩:=pole_gradient_signed_unit g pole decay (1/32) (by norm_num)
  let b:=min a s
  refine ⟨b,8*K,by positivity,?_⟩
  intro j hj
  have start (p : P) (hp : p 0<b) := data p (hp.trans_le (min_le_left ..)) j hj
  have bound:=pole_small_gradient_absorption pk start (fun p hp => tiny p (hp.trans_le (min_le_right ..)) j hj)
  obtain ⟨v,uv,err⟩:=pole_integrated_angle_limit (by positivity : 0≤8*K)
    (fun p hp => (start p hp).1.differentiableAt (by decide)) bound (fun p hp => (start p hp).2.1)
  exact ⟨v,uv,fun p hp => ⟨bound p hp,err p hp⟩⟩

/-- The entire quantitative result transfers by the actual fixed-time
spin-dilation similarity, including its differential. Both labels share one
cutoff in the radius divided by absolute height. -/
theorem pole_quantitative_on_side {d c q U w S e i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (est : PoleLogAngleEstimate g (Real.cos e) i) (decay : PoleSlabGradientDecay g e i) :
    PoleQuantitativeAngles g e i := by
  obtain ⟨b,C,pc,allj⟩:=pole_unit_quantitative_limits g pole est decay
  refine ⟨b,C,pc,?_⟩
  intro j hj
  obtain ⟨v,pv,rate⟩:=allj j hj
  refine ⟨v,pv,?_⟩
  intro h side p left
  let t := -Real.log |h|
  have height : Real.exp t*h=Real.cos e := by
    dsimp [t]
    rcases pole with rfl|rfl
    · simp only [Real.cos_zero,one_mul] at side ⊢
      rw [abs_of_pos side,Real.exp_neg,Real.exp_log side,inv_mul_cancel₀ side.ne']
    · simp only [Real.cos_pi,neg_one_mul] at side ⊢
      have nh : h<0:=neg_pos.mp side
      rw [abs_of_neg nh,Real.exp_neg,Real.exp_log side,inv_neg,neg_mul,inv_mul_cancel₀ nh.ne]
  let y:=p+poleLogShift w t
  have rad : y 0=p 0-Real.log |h| := rfl
  rw [pole_fixed_angle_translate g pos inj H j h t,height,fderiv_comp_add_right]
  exact rate y (rad ▸ left)

/-- The original signed-end physical hypotheses give the full quadratic
angle and gradient estimates, without an additional analytic limit hypothesis. -/
theorem pole_physical_quantitative_angles {d c q U w S e s δ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) : PoleQuantitativeAngles g e i :=
  pole_quantitative_on_side g pos inj H pole (pole_physical_log_angle pos inj g H pole E iso)
    (pole_record_slab_gradient g pos inj H pole E iso)
end
end Ericksen.Plane.Dilation
