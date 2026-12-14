import Ericksen.HarnackHolder

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open Classical
open scoped ContDiff
noncomputable section

private def squareDistance (c p : Space) := pairing (p-c) (p-c)

private theorem square_length (v : Space) : (fiveLength v)^2 = pairing v v := by
  rw [fiveLength,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),radius,
    Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (v.1 i)))]
  simp only [pairing,pow_two]

private theorem ambient_le_length (p : Space) : ‖p‖ ≤ fiveLength p := by
  rw [Prod.norm_def,max_le_iff]
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg (radius p.1)) (sq_nonneg p.2))
  change (fiveLength p)^2 = _ at h
  have nn : 0 ≤ fiveLength p := Real.sqrt_nonneg _
  constructor
  · exact (norm_le_radius _).trans (by nlinarith [sq_nonneg p.2])
  · rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (radius p.1)]

private theorem smooth_sq (c : Space) : ContDiff ℝ ∞ (squareDistance c) := by
  change ContDiff ℝ ∞ (fun p : Space => (∑ i, (p.1 i-c.1 i)*(p.1 i-c.1 i)) + (p.2-c.2)*(p.2-c.2))
  exact (ContDiff.sum fun i _ => (((contDiff_apply ℝ ℝ i).comp contDiff_fst).sub contDiff_const).mul
    (((contDiff_apply ℝ ℝ i).comp contDiff_fst).sub contDiff_const)).add
    ((contDiff_snd.sub contDiff_const).mul (contDiff_snd.sub contDiff_const))

private theorem d_sq (c p v : Space) :
    fderiv ℝ (squareDistance c) p v = 2*pairing v (p-c) := by
  have line : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hp : HasFDerivAt (squareDistance c) (fderiv ℝ (squareDistance c) p) (p + (0:ℝ) • v) := by
    simpa using ((smooth_sq c).differentiable (by simp) p).hasFDerivAt
  have dx := (hp.comp_hasDerivAt 0 line).deriv
  have ex : (squareDistance c ∘ (fun t : ℝ => p + t • v)) =
      fun t => squareDistance c p + (2*pairing v (p-c))*t + pairing v v*(t*t) := by
    funext t
    simp [Function.comp_apply,squareDistance,pairing,Fin.sum_univ_four]
    ring
  rw [ex] at dx
  have der := (((hasDerivAt_id (0:ℝ)).const_mul (2*pairing v (p-c))).const_add (squareDistance c p)).add
    (((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).const_mul (pairing v v))
  exact dx.symm.trans (by simpa using der.deriv)

private theorem transition_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have ct := (Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨m,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) ct.continuousOn
  refine ⟨max m 0,le_max_right ..,fun t => ?_⟩
  by_cases low : t < 0
  · have ev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds low).mono fun _ hs => Real.smoothTransition.zero_of_nonpos hs.le
    simp [ev.deriv_eq]
  by_cases high : 1 < t
  · have ev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds high).mono fun _ hs => Real.smoothTransition.one_of_one_le hs.le
    simp [ev.deriv_eq]
  exact (hm t ⟨le_of_not_gt low,le_of_not_gt high⟩).trans (le_max_left ..)

/-- Smooth concentric cutoffs for the true Euclidean metric. A single numerical
constant bounds the squared gradient times (R-r)² in all translated balls. -/
theorem supported_elliptic_ball_cutoffs : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Space) (r R : ℝ), 0 < r → r < R →
    ∃ η : Space → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ ellipticBall c R ∧
      (∀ p ∈ ellipticBall c r, η p = 1) ∧
      ∀ p, (if p ∈ ellipticBall c R then K/(R-r)^2 else 0) ≥
        pairing (cartesianGradient η p) (cartesianGradient η p) := by
  obtain ⟨M,hM,bd⟩ := transition_deriv_bound
  refine ⟨16*M^2,by positivity,?_⟩
  intro c r R hr hR
  let s := (r+R)/2
  have rs : r < s := by dsimp [s]; linarith
  have sr : s < R := by dsimp [s]; linarith
  have hs := hr.trans rs
  let a := s^2-r^2
  have ha : 0 < a := sub_pos.mpr ((sq_lt_sq₀ hr.le hs.le).mpr rs)
  let t := fun p => (s^2-squareDistance c p)/a
  let η := fun p => Real.smoothTransition (t p)
  have dt : ContDiff ℝ ∞ t := (contDiff_const.sub (smooth_sq c)).div_const _
  have de : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp dt
  have outside (p : Space) (big : s ≤ fiveLength (p-c)) : η p = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by
      rw [squareDistance,←square_length]; exact pow_le_pow_left₀ hs.le big 2)) ha.le
  have comp : HasCompactSupport η := HasCompactSupport.intro (isCompact_closedBall c s) (fun p hp => by
    apply outside
    apply (le_of_lt (lt_of_not_ge (fun h => hp (Metric.mem_closedBall.mpr h)))).trans
    simpa [dist_eq_norm] using ambient_le_length (p-c))
  have lengthContinuous : Continuous (fun p : Space => fiveLength (p-c)) := by
    unfold fiveLength radius
    fun_prop
  have sub : tsupport η ⊆ {p | fiveLength (p-c) ≤ s} :=
    closure_minimal (fun p hp => le_of_not_gt (fun h => hp (outside p h.le)))
      (isClosed_le lengthContinuous continuous_const)
  refine ⟨η,de,comp,fun p hp => (sub hp).trans_lt sr,?_,?_⟩
  · intro p hp
    apply Real.smoothTransition.one_of_one_le
    apply (one_le_div ha).mpr
    change s^2-r^2 ≤ s^2-squareDistance c p
    rw [squareDistance,←square_length]
    exact sub_le_sub_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt hp) 2) _
  · intro p
    let G := cartesianGradient η p
    by_cases reg : fiveLength (p-c) ≤ s
    · have mem : p ∈ ellipticBall c R := reg.trans_lt sr
      rw [if_pos mem]
      have dh : HasFDerivAt t (a⁻¹ • (-fderiv ℝ (squareDistance c) p)) p := by
        simpa [t,div_eq_mul_inv,mul_comm] using (((smooth_sq c).differentiable (by simp) p).hasFDerivAt.const_sub (s^2)).const_mul a⁻¹
      have chain := (Real.smoothTransition.contDiff.differentiable (by norm_num : (1:WithTop ℕ∞) ≤ (2:ℕ)) (t p)).hasDerivAt.comp_hasFDerivAt p dh
      let b := -(2*deriv Real.smoothTransition (t p)/a)
      have rep : pairing G G = b*pairing G (p-c) := by
        calc
          pairing G G = fderiv ℝ η p G := pairing_gradient_eq_fderiv ((de.differentiable (by simp)).differentiableAt) G
          _ = _ := by
            rw [show fderiv ℝ η p = _ from chain.fderiv]
            simp [b,d_sq,div_eq_mul_inv,smul_eq_mul]
            ring
      have cs := pairing_sq_le G (p-c)
      have a1 : (pairing G G)^2 ≤ (b^2*pairing (p-c) (p-c))*pairing G G := by
        calc
          _ = b^2*(pairing G (p-c))^2 := by conv_lhs => rw [rep]; rw [mul_pow]
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg b)]
      have bound : pairing G G ≤ b^2 * pairing (p-c) (p-c) := by
        by_cases z : pairing G G = 0
        · rw [z]; exact mul_nonneg (sq_nonneg _) (pairing_nonneg _)
        · exact (le_of_mul_le_mul_right (by simpa [pow_two] using a1) (lt_of_le_of_ne (pairing_nonneg G) (Ne.symm z)))
      apply bound.trans
      rw [←square_length]
      have lbd : |b| * fiveLength (p-c) ≤ 4*M/(R-r) := by
        have posgap : 0 < R-r := sub_pos.mpr hR
        have factor : (R-r)*s ≤ 2*a := by dsimp [a,s]; nlinarith [mul_nonneg hr.le posgap.le]
        have between := mul_le_mul (bd (t p)) reg (Real.sqrt_nonneg _) hM
        dsimp [b]
        rw [abs_neg,abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<2)]
        rw [div_mul_eq_mul_div]
        apply (div_le_div_iff₀ ha posgap).mpr
        nlinarith only [mul_le_mul_of_nonneg_right between posgap.le,mul_le_mul_of_nonneg_left factor hM]
      have sq := (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (sub_nonneg.mpr hR.le))).mpr lbd
      simpa only [mul_pow,div_pow,sq_abs,show (4:ℝ)^2 = 16 by norm_num] using sq
    · have near : η =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
        have cont : Continuous (fun q => fiveLength (q-c)) := by unfold fiveLength radius; fun_prop
        filter_upwards [continuousAt_const.eventually_lt cont.continuousAt (lt_of_not_ge reg)] with q hq
        exact outside q hq.le
      have zero : pairing G G = 0 := by
        rw [show pairing G G = fderiv ℝ η p G from pairing_gradient_eq_fderiv ((de.differentiable (by simp)).differentiableAt) G,near.fderiv_eq]
        simp
      change pairing G G ≤ _
      rw [zero]
      split <;> positivity

/-- Smooth cutoffs with a uniform gradient bound on translated Euclidean balls. -/
theorem elliptic_ball_cutoffs : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Space) (r R : ℝ), 0 < r → r < R →
    ∃ η : Space → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ p ∈ ellipticBall c r, η p = 1) ∧
      ∀ p, (if p ∈ ellipticBall c R then K/(R-r)^2 else 0) ≥
        pairing (cartesianGradient η p) (cartesianGradient η p) := by
  obtain ⟨K,hK,cut⟩ := supported_elliptic_ball_cutoffs
  refine ⟨K,hK,fun c r R hr hR => ?_⟩
  obtain ⟨η,reg,comp,_,one,grad⟩ := cut c r R hr hR
  exact ⟨η,reg,comp,one,grad⟩

end
end Ericksen.Plane.RadialLift
