import Ericksen.BallPoincareSegments

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

private theorem measurable_ball (c : Space) (r : ℝ) : MeasurableSet (ellipticBall c r) := by
  apply IsOpen.measurableSet
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

private theorem compact_cover (c : Space) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set Space, IsCompact K ∧ ellipticBall c r ⊆ K := by
  obtain ⟨_,_,cut⟩ := elliptic_ball_cutoffs
  obtain ⟨η,_,hc,one,_⟩ := cut c r (r+1) hr (by linarith)
  exact ⟨_,hc,fun p hp => subset_tsupport η (by simp [Function.mem_support,one p hp])⟩

private theorem length_sq (v : Space) : fiveLength v ^ 2 = pairing v v := by
  rw [fiveLength,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),radius,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [pairing,pow_two]

/-- Moving an endpoint to the chord midpoint travels at most one ball radius. -/
theorem chord_midpoint_length (c : Space) {r : ℝ} {x y : Space}
    (hx : x ∈ ellipticBall c r) (hy : y ∈ ellipticBall c r) :
    let d := (1/2 : ℝ) • (y-x)
    pairing d d ≤ r^2 := by
  intro d
  have dist := fiveLength_triangle (y-c) (c-x)
  rw [sub_add_sub_cancel,fiveLength_sub_comm c x] at dist
  change fiveLength (x-c) < r at hx
  change fiveLength (y-c) < r at hy
  have diameter : fiveLength (y-x) ≤ 2*r := by linarith
  have bounds := pow_le_pow_left₀ (Real.sqrt_nonneg _) diameter 2
  have eq : pairing d d = (1/2 : ℝ)^2 * pairing (y-x) (y-x) := by
    simp [d,pairing,Fin.sum_univ_four]; ring
  rw [eq,←length_sq]
  change fiveLength (y-x)^2 ≤ (2*r)^2 at bounds
  linarith only [bounds]

/-- Continuous integrands on a translated ball and a bounded time interval
may be integrated in either order, even though the spatial ball is open. -/
theorem chord_time_swap {F : Space × ℝ → ℝ} (hF : Continuous F) (c : Space)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in ellipticBall c r, ∫ t in Ioc (0:ℝ) 1, F (x,t)) =
      ∫ t in Ioc (0:ℝ) 1, ∫ x in ellipticBall c r, F (x,t) := by
  obtain ⟨K,hK,sub⟩ := compact_cover c hr
  apply integral_integral_swap
  change Integrable F ((volume.restrict _).prod (volume.restrict _))
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
    (Set.prod_mono sub Ioc_subset_Icc_self)

/-- The Cartesian energy density of a globally C¹ scalar function is continuous. -/
theorem continuous_cartesian_energy {V : Space → ℝ} (reg : ContDiff ℝ 1 V) :
    Continuous (fun p => pairing (cartesianGradient V p) (cartesianGradient V p)) := by
  have comp (v : Space) : Continuous (fun p => pairing v (cartesianGradient V p)) := by
    simp_rw [pairing_gradient_eq_fderiv (reg.differentiable le_rfl _)]
    exact (reg.continuous_fderiv le_rfl).clm_apply continuous_const
  have cg : Continuous (cartesianGradient V) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      simpa [pairing,Ericksen.Local.basisVector] using comp (Ericksen.Local.basisVector i,0)
    · simpa [pairing] using comp (0,1)
  exact (show Continuous (fun v : Space => pairing v v) by unfold pairing; fun_prop).comp cg

/-- Squared variation to the chord midpoint, integrated over the moving
endpoint with the other endpoint fixed. The constant 32 is uniform in that
endpoint, the ball center, and the radius. -/
theorem smooth_midpoint_average {V : Space → ℝ} (reg : ContDiff ℝ 1 V) (c : Space)
    {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ∈ ellipticBall c r) :
    (∫ x in ellipticBall c r, (V x - V ((1/2:ℝ) • x + (1/2:ℝ) • y))^2) ≤
      32*r^2*∫ x in ellipticBall c r, pairing (cartesianGradient V x) (cartesianGradient V x) := by
  let B := ellipticBall c r
  let e := fun x => pairing (cartesianGradient V x) (cartesianGradient V x)
  let M := fun x : Space => (1/2:ℝ) • x + (1/2:ℝ) • y
  let F := fun z : Space × ℝ => e ((1-z.2/2) • z.1 + (z.2/2) • y)
  have ce : Continuous e := continuous_cartesian_energy reg
  have cf : Continuous F := ce.comp (by fun_prop)
  have ei := integrableOn_ellipticBall ce.locallyIntegrable c hr
  have sint : IntegrableOn (fun x => (V x-V (M x))^2) B :=
    integrableOn_ellipticBall ((reg.continuous.sub (reg.continuous.comp (by dsimp [M]; fun_prop))).pow 2).locallyIntegrable c hr
  let I := Ioc (0:ℝ) 1
  have timeInt : Continuous (fun x => ∫ t in (0:ℝ)..1, F (x,t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cf
  have timeEq (x : Space) : (∫ t in (0:ℝ)..1, F (x,t)) = ∫ t in I, F (x,t) :=
    intervalIntegral.integral_of_le (by norm_num)
  have bound (x : Space) (hx : x ∈ B) :
      (V x-V (M x))^2 ≤ r^2*(∫ t in (0:ℝ)..1, F (x,t)) := by
    have d : M x - x = (1/2:ℝ) • (y-x) := by dsimp [M]; module
    have path (t : ℝ) : x + t • (M x-x) = (1-t/2) • x + (t/2) • y := by rw [d]; module
    have seg := smooth_segment_energy reg x (M x)
    dsimp only at seg
    simp_rw [path] at seg
    rw [d] at seg
    rw [show (V x - V (M x))^2 = (V (M x)-V x)^2 by ring]
    exact seg.trans (mul_le_mul_of_nonneg_right (chord_midpoint_length c hx hy)
      (intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => pairing_nonneg _)))
  calc
    _ ≤ ∫ x in B, r^2*(∫ t in (0:ℝ)..1, F (x,t)) := setIntegral_mono_on sint
      ((integrableOn_ellipticBall timeInt.locallyIntegrable c hr).const_mul _) (measurable_ball c r) bound
    _ = r^2*∫ t in I, ∫ x in B, F (x,t) := by
      simp_rw [integral_const_mul,timeEq]; rw [chord_time_swap cf c hr]
    _ ≤ r^2*∫ _t in I, (32:ℝ)*(∫ x in B, e x) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      obtain ⟨K,hK,sub⟩ := compact_cover c hr
      have prodInt : Integrable F ((volume.restrict B).prod (volume.restrict I)) := by
        rw [Measure.prod_restrict]
        exact (cf.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
          (Set.prod_mono sub Ioc_subset_Icc_self)
      apply setIntegral_mono_on prodInt.integral_prod_right (by simp [I]) measurableSet_Ioc
      intro t ht
      have a : (1/2:ℝ) ≤ 1-t/2 := by linarith [ht.2]
      have b : 1-t/2 ≤ 1 := by linarith [ht.1]
      simpa [F,show (1:ℝ)-(1-t/2) = t/2 by ring] using
        half_chord_integral (f := e) c y hy a b ei (fun _ _ => pairing_nonneg _)
    _ = _ := by simp [I,Real.volume_real_Ioc,B,e]; ring

end
end Ericksen.Plane.RadialLift
