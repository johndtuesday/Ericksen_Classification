import Ericksen.MeasurableProfileBalance
import Ericksen.WeightedLiouvilleReduction

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

open MeasureTheory Ericksen.Plane.RadialLift

/-- Measurable radial entries with a pointwise spectral bound give the full
five-dimensional measurable elliptic field, including all transverse directions. -/
theorem rough_radial_ellipticity {A : P→Fin 2→Fin 2→ℝ} {lo H : ℝ}
    (meas : measurableLiftEntries A) (hH : 0≤H)
    (entries : ∀ y : P,0<y 0 → ∀ i j,A y i j=A y j i ∧ |A y i j|≤H)
    (lower : ∀ y : P,0<y 0 → ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j) :
    EllipticField (liftedCoefficient A) lo (2*H) := by
  refine ⟨fun v=>measurable_lift_action meas (D:=fun _=>v) aestronglyMeasurable_const,?_⟩
  filter_upwards [ae_positive_radius] with p hp
  have u:=direction_unit p.1 hp
  exact ⟨coefficient_symmetric _ (entries _ hp 1 0).1 _,
    fun v=>⟨coefficient_coercive _ lo (lower _ hp) _ u v,coefficient_upper _ hH (fun i j=>(entries _ hp i j).2) _ u v⟩⟩

/-- The punctured lifted equation for bounded measurable coefficients implies
the full weak solution across the axis, including the distributional gradient.
No boundary value, trace, or regularity of the mobility at the axis is needed. -/
theorem rough_meridian_weak_solution {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : measurableLiftEntries A) (hH : 0≤H) (hC : 0≤C)
    (entries : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    (weak : puncturedMeridianBalance A ψ) :
    WeakSolution (liftedCoefficient A) (scalarLift ψ) (cartesianGradient (scalarLift ψ)) := by
  let Z : P→Fin 2→Fin 2→ℝ:=fun _ _ _=>0
  have ref:=weak_axis_extension Z ψ 0 C le_rfl hC (fun _ _=>contDiffOn_const) reg
    (fun _ _ _ _=>by simp [Z]) grad (by intro y _;simp [Z,quotientFlux])
  refine ⟨scalar_aestronglyMeasurable reg.continuousOn,gradient_aestronglyMeasurable reg,ref.1,?_⟩
  intro φ sm hc
  have h:=measurable_profile_balance meas hH hC entries reg grad weak sm hc (F:=fun _=>1) contDiff_const
    (M:=1) (N:=0) (fun _=>by norm_num) (fun _=>by simp)
  refine ⟨(ref.2 φ sm hc).1,?_,?_⟩
  · simpa only [one_mul] using h.2.1
  · simpa [deriv_const] using h.2.2

/-- Given the scale-uniform weak interior estimate, the measurable-mobility
Liouville conclusion follows from the punctured lifted weak equation alone.
The hypothesis on interior estimates is explicit. -/
theorem rough_meridian_liouville_of_interior (est : interiorMeanHolder)
    {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {lo H C : ℝ}
    (meas : measurableLiftEntries A) (hl : 0<lo) (hH : 0≤H) (hC : 0≤C)
    (entries : ∀ y : P,0<y 0 → ∀ i j,A y i j=A y j i ∧ |A y i j|≤H)
    (lower : ∀ y : P,0<y 0 → ∀ v : P,lo*(∑ i,v i^2)≤∑ i,∑ j,v i*A y i j*v j)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    (weak : puncturedMeridianBalance A ψ) : ∃ c : ℝ,EqOn ψ (fun _=>c) {y | 0<y 0} := by
  have field:=rough_radial_ellipticity meas hH entries lower
  have sol:=rough_meridian_weak_solution meas hH hC (fun y hy i j=>(entries y hy i j).2) reg grad weak
  have ord : lo≤2*H := by
    have h:=lower (![1,0]:P) one_pos (![1,0]:P)
    simp [Fin.sum_univ_two] at h
    linarith [(le_abs_self (A ![1,0] 0 0)).trans (entries _ one_pos 0 0).2]
  apply phase_constant_of_equal_continuity_values reg.continuousOn
  exact fun _ _ cp cq=>equal_at_continuity_points est hl ord field sol (fun L=>ψ ![L,0])
    (fun _ hL=>centered_ball_average hC reg grad hL) cp cq

end
end Ericksen.Variable
