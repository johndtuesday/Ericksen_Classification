import Ericksen.PositiveMeridianTests
import Ericksen.QuotientWorkIntegrals
import Ericksen.CubicMeridianDisintegration
import Ericksen.RoughMeridianLiouville

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- The weighted two-dimensional weak equation, tested at positive distance from the axis. -/
def quotientMeridianBalance (A : P→Fin 2→Fin 2→ℝ) (ψ : P→ℝ) : Prop :=
  ∀ t : P→ℝ,ContDiff ℝ 1 t → HasCompactSupport t →
    (∃ ε : ℝ,0<ε ∧ ∀ y : P,y 0≤ε → t y=0) → ∫ y,meridianWork A ψ t y=0

set_option maxHeartbeats 800000 in
/-- The weak quotient equation annihilates the Cartesian work on each individual
unit ray. The test can have arbitrary angular dependence before restriction. -/
theorem weak_meridian_ray {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H : ℝ}
    (meas : ∀ i j,Measurable (fun y=>A y i j)) (hH : 0≤H)
    (bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H) (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0})
    (weak : quotientMeridianBalance A ψ) {t : Space→ℝ} (ct : ContDiff ℝ 1 t) (hc : HasCompactSupport t)
    {ε : ℝ} (ep : 0<ε) (cut : ∀ p : Space,radius p.1≤ε → t p=0) {n : X} (unit : radius n=1) :
    ∫ r in Ioi (0:ℝ),r^3*(∫ z : ℝ,pairing (constitutiveField A ψ (r • n,z)) (cartesianGradient t (r • n,z)))=0 := by
  let s := positiveRayTest n t
  have cs := positiveRayTest_regular unit ct ep cut
  have ks := positiveRayTest_compact unit hc
  have zs : ∀ y : P,y 0≤ε → s y=0 := fun _ h=>positiveRayTest_cut unit cut h
  have iw := meridianWork_integrable meas hH bound reg cs ks ep zs
  have op : IsOpen {y : P | 0<y 0} := isOpen_lt continuous_const (continuous_apply _)
  have zw (y : P) (hy : y 0≤0) : meridianWork A ψ s y=0 := by
    simp [meridianWork,cut_fderiv_zero zs (hy.trans_lt ep)]
  apply Eq.trans _ (weak s cs ks ⟨ε,ep,zs⟩)
  rw [integral_positive_meridian iw zw]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^3*(∫ z : ℝ,pairing (constitutiveField A ψ (r • n,z)) (cartesianGradient t (r • n,z)))=_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  let y : P := ![r,z]
  have hy : 0<y 0 := hr
  change r^3*pairing (constitutiveField A ψ (meridianRay n y)) (cartesianGradient t (meridianRay n y))=meridianWork A ψ s y
  unfold meridianWork
  exact congrArg (r^3*·) (meridian_test_pairing (A:=A) (ψ:=ψ) (n:=n) (y:=y) (t:=t) unit ct hy
    ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by decide)))

/-- A bounded measurable weak quotient with C/r phase gradient gives the
punctured five-dimensional weak equation for every compact Cartesian C¹ test. -/
theorem lift_weak_meridian_balance {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : ∀ i j,Measurable (fun y=>A y i j)) (hH : 0≤H)
    (bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H) (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0})
    (grad : halfPlaneGradientBound ψ C) (weak : quotientMeridianBalance A ψ) : puncturedMeridianBalance A ψ := by
  intro t ct hc ε ep cut
  have ml := measurable_radial_entries meas
  have ig := locally_square_flux_test (measurable_radial_flux ml reg)
    (fun K hk=>measurable_flux_local_energy ml hH bound reg grad hk) ct hc
  exact meridian_integral_zero ig fun _ unit=>weak_meridian_ray meas hH bound reg weak ct hc ep cut unit

/-- The original two-dimensional weak equation gives a global weak solution across
the lifted axis, including the distributional gradient and finite local energy. -/
theorem quotient_weak_solution {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : ∀ i j,Measurable (fun y=>A y i j)) (hH : 0≤H) (hC : 0≤C)
    (bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H) (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0})
    (grad : halfPlaneGradientBound ψ C) (weak : quotientMeridianBalance A ψ) :
    WeakSolution (liftedCoefficient A) (scalarLift ψ) (cartesianGradient (scalarLift ψ)) :=
  rough_meridian_weak_solution (measurable_radial_entries meas) hH hC bound reg grad
    (lift_weak_meridian_balance meas hH bound reg grad weak)

end
end Ericksen.Variable

