import Ericksen.EllipticOscillation

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- The two scale-independent PDE estimates used here. The L² bound is
centered on the origin and Harnack applies on translated balls and to shifts
which are nonnegative almost everywhere on the indicated ball. -/
def localBoundAndHarnack : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∃ M H : ℝ, 0 ≤ M ∧ 1 ≤ H ∧
    ∀ (B : Space → Space →ₗ[ℝ] Space) (u : Space → ℝ) (D : Space → Space),
    EllipticField B lo hi → WeakSolution B u D →
    shiftHarnack u H ∧ ∀ (L a : ℝ), 0 < L →
      let S := M * Real.sqrt ((∫ p in fiveBall L, (u p-a)^2) / volume.real (fiveBall L))
      ballRange u 0 (3*L/4) (a-S) (a+S)

/-- Discrete oscillation decay implies the Euclidean two-point Hölder estimate.
No PDE is used once the initial interval and the shifted Harnack inequality hold. -/
theorem holder_of_ball_range {H : ℝ} (hH : 1 ≤ H) :
    ∃ α : ℝ, 0 < α ∧ ∀ {u : Space → ℝ}, shiftHarnack u H →
      ∀ {L a b : ℝ}, 0 < L → a ≤ b → ballRange u 0 (3*L/4) a b →
      ∀ p ∈ fiveBall (L/2), ∀ q ∈ fiveBall (L/2), ContinuousAt u p → ContinuousAt u q →
      |u p-u q| ≤ (16:ℝ)^α*(fiveLength (p-q)/L)^α*(b-a) := by
  let θ := H/(H+1)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have θlt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let α := Real.log θ / Real.log (1/2)
  have ha : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hθ θlt) (Real.log_neg (by norm_num) (by norm_num))
  have base : (1/2:ℝ)^α = θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),show Real.log (1/2)*α = Real.log θ by
      dsimp [α]; field_simp [(Real.log_neg (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)).ne]]
    exact Real.exp_log hθ
  refine ⟨α,ha,?_⟩
  intro u har L a b hL ab init p hp q hq cp cq
  let d := fiveLength (p-q)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have h := mem_fiveBall_iff_length (x := p) (half_pos hL) |>.mp hp
  have h' := mem_fiveBall_iff_length (x := q) (half_pos hL) |>.mp hq
  by_cases z : d = 0
  · have peq := sub_eq_zero.mp (fiveLength_eq_zero.mp z)
    subst q
    simp only [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hL.le) _)) (sub_nonneg.mpr ab)
  have pos : 0 < d := lt_of_le_of_ne hd (Ne.symm z)
  have inside : ballRange u p (L/4) a b := by
    filter_upwards [init] with x hx hx'
    apply hx
    change fiveLength (x-p) < L/4 at hx'
    change fiveLength (x-0) < 3*L/4
    rw [sub_zero]
    have tri := fiveLength_triangle (x-p) p
    rw [sub_add_cancel] at tri
    linarith
  let x := 8*(d/L)
  have xpos : 0 < x := by dsimp [x]; positivity
  have product : (16*(d/L))^α = (16:ℝ)^α*(d/L)^α := Real.mul_rpow (by norm_num) (by positivity)
  by_cases small : x ≤ 1
  · obtain ⟨n,lower,upper⟩ := exists_nat_pow_near_of_lt_one xpos small (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    have near : d < (L/4)*(1/2:ℝ)^n := by
      have cross := mul_le_mul_of_nonneg_right upper hL.le
      dsimp [x] at cross
      rw [mul_assoc,div_mul_cancel₀ d hL.ne'] at cross
      nlinarith
    have pin : p ∈ ellipticBall p ((L/4)*(1/2:ℝ)^n) := by
      change fiveLength (p-p) < _
      rw [sub_self,fiveLength_eq_zero.mpr rfl]; positivity
    have qin : q ∈ ellipticBall p ((L/4)*(1/2:ℝ)^n) := by
      change fiveLength (q-p) < _
      rw [fiveLength_sub_comm]; exact near
    have shrink := harnack_dyadic_difference hH har (by positivity) ab inside n pin qin cp cq
    apply shrink.trans
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ab)
    change θ^n ≤ (16:ℝ)^α*(d/L)^α
    rw [←product,←base,Real.rpow_pow_comm (by norm_num : 0 ≤ (1/2:ℝ))]
    apply Real.rpow_le_rpow (by positivity) _ ha.le
    rw [pow_succ] at lower
    change (1/2:ℝ)^n * (1/2) < 8*(d/L) at lower
    linarith
  · have big : 1 ≤ (16*(d/L))^α := Real.one_le_rpow (by dsimp [x] at small; linarith) ha.le
    have pin : p ∈ ellipticBall 0 (3*L/4) := by change fiveLength (p-0) < _; rw [sub_zero]; linarith
    have qin : q ∈ ellipticBall 0 (3*L/4) := by change fiveLength (q-0) < _; rw [sub_zero]; linarith
    have P := interval_at_continuity init pin cp
    have Q := interval_at_continuity init qin cq
    have w : |u p-u q| ≤ b-a := abs_le.mpr ⟨by linarith [P.1,Q.2],by linarith [P.2,Q.1]⟩
    apply w.trans
    simpa only [one_mul,product] using mul_le_mul_of_nonneg_right big (sub_nonneg.mpr ab)

/-- Both local estimates together suffice for the archived interiorMeanHolder
statement with constants depending only on the ellipticity bounds. -/
theorem interiorMeanHolder_of_localBoundAndHarnack (input : localBoundAndHarnack) : interiorMeanHolder := by
  intro lo hi hlo order
  obtain ⟨M,H,hM,hH,est⟩ := input lo hi hlo order
  obtain ⟨α,hα,holder⟩ := holder_of_ball_range hH
  refine ⟨2*M*(16:ℝ)^α,α,by positivity,hα,?_⟩
  intro B u D coeff weak L a hL p hp q hq cp cq
  obtain ⟨har,localBound⟩ := est B u D coeff weak
  let m := Real.sqrt ((∫ x in fiveBall L, (u x-a)^2) / volume.real (fiveBall L))
  have hm : 0 ≤ M*m := mul_nonneg hM (Real.sqrt_nonneg _)
  have res := holder har hL (show a-M*m ≤ a+M*m by linarith) (localBound L a hL) p hp q hq cp cq
  apply res.trans_eq
  change _ = 2*M*(16:ℝ)^α*(fiveLength (p-q)/L)^α*m
  ring

end
end Ericksen.Plane.RadialLift
