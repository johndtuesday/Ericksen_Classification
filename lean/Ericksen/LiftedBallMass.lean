import Ericksen.AxisEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff Pointwise
noncomputable section

/-- Open Euclidean five-ball, in the Cartesian product model used for the lift. -/
def fiveBall (L : ℝ) : Set Space := {p | (radius p.1)^2 + p.2^2 < L^2}

/-- Surface-area factor for radial integration in four transverse coordinates. -/
def radialFactor : ℝ := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem radialFactor_pos : 0 < radialFactor := by
  have pos := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 4)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  exact mul_pos (by norm_num) pos

private theorem radius_continuous : Continuous radius := by unfold radius; fun_prop

/-- Exact polar integration of a radial profile in the original Cartesian volume.
The norm in the Haar polar formula is the Euclidean transverse norm. -/
theorem integral_radius (f : ℝ → ℝ) :
    (∫ x : X, f (radius x)) = radialFactor * ∫ r in Ioi (0:ℝ), r^3 * f r := by
  let E := EuclideanSpace ℝ (Fin 4)
  let e := EuclideanSpace.measurableEquiv (Fin 4)
  have eq (x : E) : radius (e x) = ‖x‖ := by
    rw [PiLp.norm_eq_of_L2]
    simp [radius,Real.norm_eq_abs,sq_abs,e,EuclideanSpace.coe_measurableEquiv]
  have mp := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).integral_comp' (fun x => f (radius x))
  change (∫ x : E, f (radius (e x))) = _ at mp
  rw [←mp]
  simp_rw [eq]
  rw [integral_fun_norm_addHaar]
  have dim : Module.finrank ℝ E = 4 := by simp [E]
  rw [dim]
  simp [radialFactor,smul_eq_mul,nsmul_eq_mul,E,mul_assoc]

private theorem integral_disk (f : ℝ → ℝ) (L : ℝ) :
    (∫ x in {x : X | radius x ≤ L}, f (radius x)) =
      radialFactor * ∫ r in Ioc (0:ℝ) L, r^3 * f r := by
  let disk : Set X := {x | radius x ≤ L}
  have dm : MeasurableSet disk := (isClosed_le radius_continuous continuous_const).measurableSet
  have left (x : X) : disk.indicator (fun x => f (radius x)) x =
      (Iic L).indicator f (radius x) := by
    by_cases h : radius x ≤ L <;> simp [disk,Set.indicator,h]
  rw [←integral_indicator dm]
  simp_rw [left]
  rw [integral_radius]
  congr 1
  have right (r : ℝ) : r^3 * (Iic L).indicator f r = (Iic L).indicator (fun t => t^3 * f t) r := by
    by_cases h : r ≤ L <;> simp [Set.indicator,h]
  simp_rw [right]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm]
  rfl

/-- Fubini and transverse polar coordinates on a positive-radius cylinder,
including the null axis on the Cartesian side. -/
theorem cylinder_polar_integral (f : ℝ × ℝ → ℝ) (L : ℝ)
    (hc : IntegrableOn (fun p : Space => f (radius p.1,p.2))
      ({x : X | radius x ≤ L} ×ˢ Ioc (-L) L))
    (hq : IntegrableOn (fun y : ℝ × ℝ => y.1^3 * f y)
      (Ioc (0:ℝ) L ×ˢ Ioc (-L) L) (volume.prod volume)) :
    (∫ p in {x : X | radius x ≤ L} ×ˢ Ioc (-L) L, f (radius p.1,p.2)) =
    radialFactor * ∫ y in Ioc (0:ℝ) L ×ˢ Ioc (-L) L, y.1^3 * f y ∂volume.prod volume := by
  rw [Measure.volume_eq_prod] at hc ⊢
  rw [setIntegral_prod _ hc, setIntegral_prod _ hq]
  have t := integral_disk (fun r => ∫ z in Ioc (-L) L, f (r,z)) L
  simpa only [integral_const_mul] using t

private theorem ball_subset_cylinder {L : ℝ} (hp : 0 < L) :
    fiveBall L ⊆ {x : X | radius x ≤ L} ×ˢ Ioc (-L) L := by
  intro p h
  change (radius p.1)^2 + p.2^2 < L^2 at h
  exact ⟨by change radius p.1 ≤ L; nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg (radius p.1)],
    by nlinarith [sq_nonneg (radius p.1)]⟩

private theorem centered_cylinder_integrable {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (L : ℝ) :
    IntegrableOn (fun p : Space => (scalarLift ψ p - ψ ![L,0])^2)
      ({x : X | radius x ≤ L} ×ˢ Ioc (-L) L) := by
  let K := Metric.closedBall (0:X) L ×ˢ Icc (-L) L
  have hk : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have sub : {x : X | radius x ≤ L} ×ˢ Ioc (-L) L ⊆ K := by
    intro p hp
    exact ⟨Metric.mem_closedBall.mpr (by simpa using (norm_le_radius p.1).trans hp.1),hp.2.1.le,hp.2.2⟩
  let a := ψ ![L,0]
  have hi := (local_phase_and_gradient_energy hC hψ grad hk).1
  have const : IntegrableOn (fun _ : Space => 2*a^2) K :=
    integrableOn_const.mpr (.inr hk.measure_lt_top)
  refine IntegrableOn.mono_set (t := K) ?_ sub
  apply ((hi.const_mul 2).add const).mono'
    (((scalar_aestronglyMeasurable hψ.continuousOn).sub aestronglyMeasurable_const).pow 2).restrict
  filter_upwards with p
  change ‖(scalarLift ψ p-a)^2‖ ≤ 2*(scalarLift ψ p)^2 + 2*a^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (scalarLift ψ p + a)]

set_option maxHeartbeats 800000 in
/-- The centered Cartesian ball mass is at most radialFactor C² L⁵.
The phase reference varies with L but the coefficient is independent of L. -/
theorem centered_ball_mass {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun p : Space => (scalarLift ψ p - ψ ![L,0])^2) (fiveBall L) ∧
      (∫ p in fiveBall L, (scalarLift ψ p - ψ ![L,0])^2) ≤ (radialFactor*C^2)*L^5 := by
  let f := fun y : ℝ × ℝ => (ψ ![y.1,y.2] - ψ ![L,0])^2
  have cart := centered_cylinder_integrable hC hψ grad L
  obtain ⟨hq,hm⟩ := weighted_phase_cylinder_mass hC (hψ.differentiableOn (by norm_num)) grad hL
  have hc : IntegrableOn (fun p : Space => f (radius p.1,p.2))
      ({x : X | radius x ≤ L} ×ˢ Ioc (-L) L) := cart
  have hquot : IntegrableOn (fun y : ℝ × ℝ => y.1^3 * f y)
      (Ioc (0:ℝ) L ×ˢ Ioc (-L) L) (volume.prod volume) := hq
  have transfer := cylinder_polar_integral f L hc hquot
  let cyl := {x : X | radius x ≤ L} ×ˢ Ioc (-L) L
  let F := fun p : Space => f (radius p.1,p.2)
  have sub : fiveBall L ⊆ cyl := ball_subset_cylinder hL
  have nn : 0 ≤ᵐ[volume.restrict cyl] F := Eventually.of_forall (fun p => sq_nonneg _)
  refine ⟨cart.mono_set sub,?_⟩
  calc
    (∫ p in fiveBall L, F p) ≤ ∫ p in cyl, F p := setIntegral_mono_set hc nn sub.eventuallyLE
    _ = _ := transfer
    _ ≤ radialFactor * (C^2 * L^5) := mul_le_mul_of_nonneg_left hm radialFactor_pos.le
    _ = _ := (mul_assoc ..).symm

end
end Ericksen.Plane.RadialLift
