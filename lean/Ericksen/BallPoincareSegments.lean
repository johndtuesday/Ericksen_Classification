import Ericksen.LogBallEnergy

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Ericksen.Plane.RadialLift
noncomputable section


/-- The segment estimate used in an elementary proof of the smooth-ball
Poincaré inequality. The line parameter has Lebesgue measure on [0,1]. -/
theorem smooth_segment_energy {V : Space → ℝ} (reg : ContDiff ℝ 1 V) (p q : Space) :
    let d := q-p
    let x := fun t : ℝ => p+t • d
    let G := fun t => cartesianGradient V (x t)
    (V q - V p)^2 ≤ pairing d d * ∫ t in (0:ℝ)..1, pairing (G t) (G t) := by
  intro d x G
  let f := fun t : ℝ => fderiv ℝ V (x t) d
  let g := fun t : ℝ => pairing (G t) (G t)
  have line (t : ℝ) : HasDerivAt x d t := by
    simpa [x] using ((hasDerivAt_id t).smul_const d).const_add p
  have cf : Continuous f := (reg.continuous_fderiv le_rfl |>.comp
    (show Continuous x from continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have derivs (t : ℝ) : HasDerivAt (fun t => V (x t)) (f t) t :=
    ((reg.differentiable le_rfl (x t)).hasFDerivAt.comp_hasDerivAt t (line t))
  have mass : (∫ t in (0:ℝ)..1, f t) = V q-V p := by
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_ : t ∈ uIcc (0:ℝ) 1) => derivs t)
      (cf.intervalIntegrable ..)
    simpa [x,d] using ft
  let m := V q-V p
  have variance : m^2 ≤ ∫ t in (0:ℝ)..1, (f t)^2 := by
    have identity (t : ℝ) : (f t-m)^2 = (f t)^2 - (2*m)*(f t)+m^2 := by ring
    have nonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (fun t : ℝ => sq_nonneg (f t-m))
    simp_rw [identity] at nonneg
    rw [intervalIntegral.integral_add (((cf.pow 2).sub (continuous_const.mul cf)).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),intervalIntegral.integral_sub ((cf.pow 2).intervalIntegrable ..)
        ((continuous_const.mul cf).intervalIntegrable ..),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,mass] at nonneg
    simp only [sub_zero,one_smul] at nonneg
    dsimp [m] at *
    linarith only [nonneg]
  have comp (v : Space) : Continuous (fun t => pairing v (G t)) := by
    have eq : (fun t => pairing v (G t)) = fun t => fderiv ℝ V (x t) v := by
      funext t; exact pairing_gradient_eq_fderiv (reg.differentiable le_rfl _) v
    rw [eq]
    exact (reg.continuous_fderiv le_rfl |>.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have cG : Continuous G := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      simpa [pairing,Ericksen.Local.basisVector] using comp (Ericksen.Local.basisVector i,0)
    · simpa [pairing] using comp (0,1)
  have cg : Continuous g := (show Continuous (fun v : Space => pairing v v) by unfold pairing; fun_prop).comp cG
  have pt (t : ℝ) : (f t)^2 ≤ pairing d d*g t := by
    have eq : f t = pairing d (G t) := (pairing_gradient_eq_fderiv (reg.differentiable le_rfl _) d).symm
    rw [eq]
    exact pairing_sq_le _ _
  have cmp := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((cf.pow 2).intervalIntegrable ..) ((continuous_const.mul cg).intervalIntegrable ..) (fun t _ => pt t)
  rw [intervalIntegral.integral_const_mul] at cmp
  exact variance.trans cmp

private theorem fiveLength_smul (t : ℝ) (v : Space) (ht : 0 ≤ t) : fiveLength (t • v) = t*fiveLength v := by
  have sq (w : Space) : fiveLength w ^ 2 = pairing w w := by
    rw [fiveLength,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),radius,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp [pairing,pow_two]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))).mp
  change fiveLength (t • v)^2 = (t*fiveLength v)^2
  rw [mul_pow,sq,sq]
  simp [pairing,Fin.sum_univ_four]
  ring

private theorem ball_convex (c : Space) (r : ℝ) : Convex ℝ (ellipticBall c r) := by
  intro p hp q hq a b ha hb hab
  change fiveLength ((a • p+b • q)-c) < r
  have eq : (a • p+b • q)-c = a • (p-c)+b • (q-c) := by
    have split : a • c+b • c = c := by rw [←add_smul,hab,one_smul]
    rw [smul_sub,smul_sub]
    nth_rw 1 [←split]
    abel
  rw [eq]
  apply (fiveLength_triangle _ _).trans_lt
  rw [fiveLength_smul _ _ ha,fiveLength_smul _ _ hb]
  change fiveLength (p-c) < r at hp
  change fiveLength (q-c) < r at hq
  rcases eq_or_lt_of_le ha with z | pos
  · simp [←z] at hab ⊢; simpa [hab] using hq
  · nlinarith only [mul_lt_mul_of_pos_left hp pos, mul_le_mul_of_nonneg_left hq.le hb,
      congrArg (fun x => x*r) hab]

/-- For the half of a chord parametrized from its nearer endpoint, the
five-dimensional change-of-variables factor is bounded by 32. -/
theorem half_chord_integral {f : Space → ℝ} (c y : Space) {r t : ℝ}
    (hy : y ∈ ellipticBall c r) (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hi : IntegrableOn f (ellipticBall c r)) (nn : ∀ x ∈ ellipticBall c r, 0 ≤ f x) :
    (∫ x in ellipticBall c r, f (t • x+(1-t) • y)) ≤ 32*∫ x in ellipticBall c r, f x := by
  let B := ellipticBall c r
  let b := (1-t) • y
  have hB : MeasurableSet B := by
    apply IsOpen.measurableSet; unfold B ellipticBall fiveLength radius; apply isOpen_lt <;> fun_prop
  have m (x : Space) (hx : x ∈ B) : t • x + b ∈ B :=
    ball_convex c r hx hy (by linarith) (by linarith) (by ring)
  let g := B.indicator f
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hg : Integrable g := (integrable_indicator_iff hB).2 hi
  have pos : 0 < t := by linarith
  have translated : Integrable (fun x => g (x+b)) :=
    ((measurePreserving_add_right volume b).integrable_comp hg.aestronglyMeasurable).2 hg
  have integr := (integrable_comp_smul_iff volume (fun x => g (x+b)) pos.ne').2 translated
  have nonneg (x : Space) : 0 ≤ g x := by
    by_cases hx : x ∈ B
    · simpa [g,hx] using nn x hx
    · simp [g,hx]
  have bound : (t^5)⁻¹ ≤ 32 := by
    rw [inv_eq_one_div,div_le_iff₀ (pow_pos pos _)]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht 5
    norm_num at h
    linarith
  calc
    _ = ∫ x in B, g (t • x+b) := setIntegral_congr_fun hB fun x hx => (Set.indicator_of_mem (m x hx) f).symm
    _ ≤ ∫ x, g (t • x+b) := setIntegral_le_integral integr (Eventually.of_forall fun _ => nonneg _)
    _ = (t^5)⁻¹ * ∫ x in B, f x := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun x => g (x+b)) t (hR := pos.le),
        integral_add_right_eq_self, show Module.finrank ℝ Space = 5 by simp [Space,X,Module.finrank_prod]]
      simp [g,integral_indicator hB,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (setIntegral_nonneg hB nn)

end
end Ericksen.Plane.RadialLift
