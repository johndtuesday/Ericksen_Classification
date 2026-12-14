import Ericksen.NestedLevelMass
import Ericksen.LevelIteration

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory
noncomputable section

private theorem ball_meas (c : Space) (L : ℝ) : MeasurableSet (ellipticBall c L) := by
  apply IsOpen.measurableSet
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

private theorem mass_nn (u : Space → ℝ) (c : Space) (R a : ℝ) : 0 ≤ excessMass u c R a :=
  integral_nonneg fun _ => sq_nonneg _

private theorem mass_mono {u : Space → ℝ} (loc : ∀ a : ℝ, LocallyIntegrable (fun p => (max (u p-a) 0)^2))
    (c : Space) {r R a b : ℝ} (hr : 0 < r) (order : r ≤ R) (level : a ≤ b) :
    excessMass u c r b ≤ excessMass u c R a := by
  apply le_trans _ (setIntegral_mono_set (integrableOn_ellipticBall (loc a) c (hr.trans_le order))
    (Eventually.of_forall fun _ => sq_nonneg _) (s := ellipticBall c r)
    (Eventually.of_forall fun p (hp : fiveLength (p-c) < r) => hp.trans_le order))
  exact setIntegral_mono_on (integrableOn_ellipticBall (loc b) c hr) (integrableOn_ellipticBall (loc a) c hr)
    (ball_meas c r) (fun p _ => pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (sub_le_sub_left level _)) 2)

private theorem upper_of_zero {u : Space → ℝ} (loc : ∀ a : ℝ, LocallyIntegrable (fun p => (max (u p-a) 0)^2))
    {c : Space} {r a : ℝ} (hr : 0 < r) (zero : excessMass u c r a = 0) :
    ∀ᵐ p : Space, p ∈ ellipticBall c r → u p ≤ a := by
  have eq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrableOn_ellipticBall (loc a) c hr)).mp zero
  apply (ae_restrict_iff' (ball_meas c r)).1
  filter_upwards [eq] with p hp
  change (max (u p-a) 0)^2 = 0 at hp
  have z := sq_eq_zero_iff.mp hp
  exact sub_nonpos.mp ((le_max_left ..).trans_eq z)

private theorem normalize_step {L M d Q t X Y : ℝ} (ht : 0 < t) (hd : 0 < d) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (small : 2^55*d^5*Q^2 ≤ L^10*M^4)
    (step : (L/(8*t))^10*(M/(2*t))^4*Y^3 ≤ d^5*X^5) :
    (128:ℝ)^3*(Y/Q)^3 ≤ t^14*(X/Q)^5 := by
  have scaled : L^10*M^4*Y^3 ≤ (2:ℝ)^34*t^14*d^5*X^5 := by
    have eq := mul_le_mul_of_nonneg_left step (show 0 ≤ (2:ℝ)^34*t^14 by positivity)
    convert eq using 1 <;> (try field_simp [ht.ne']) <;> ring
  have main := (mul_le_mul_of_nonneg_right small (pow_nonneg hy 3)).trans scaled
  apply le_of_mul_le_mul_left (a := (2:ℝ)^34*d^5*Q^5) _ (by positivity)
  convert main using 1 <;> (try field_simp [hQ.ne']) <;> ring

/-- A nested-ball level estimate forces the three-quarter-ball upper bound.
Q bounds the unnormalized outer squared excess, and the displayed smallness
condition specifies the admissible height M exactly. -/
theorem upper_bound_of_nested_levels {u : Space → ℝ} {d : ℝ} (hd : 0 < d)
    (loc : ∀ k : ℝ, LocallyIntegrable (fun p => (max (u p-k) 0)^2)) (step : nestedLevelEstimate u d)
    (c : Space) {L M Q a : ℝ} (hL : 0 < L) (hM : 0 < M) (hQ : 0 < Q)
    (base : excessMass u c L a ≤ Q) (small : 2^55*d^5*Q^2 ≤ L^10*M^4) :
    ∀ᵐ p : Space, p ∈ ellipticBall c (3*L/4) → u p ≤ a+M := by
  let t := fun n : ℕ => (2:ℝ)^n
  let r := fun n => (L/4)*(3+1/t n)
  let k := fun n => a+M*(1-1/t n)
  let U := fun n => excessMass u c (r n) (k n)
  have tp (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have tn (n : ℕ) : t (n+1) = 2*t n := by dsimp [t]; ring
  have rgap (n : ℕ) : r n-r (n+1) = L/(8*t n) := by
    dsimp only [r]; rw [tn]; field_simp [(tp n).ne']; ring
  have kgap (n : ℕ) : k (n+1)-k n = M/(2*t n) := by
    dsimp only [k]; rw [tn]; field_simp [(tp n).ne']; ring
  have rp (n : ℕ) : 0 < r n := by dsimp [r,t]; positivity
  have est := scaled_level_decay (z := fun n => U n/Q) (fun n => div_nonneg (mass_nn ..) hQ.le)
    ((div_le_one hQ).mpr (by
      have rr : r 0 = L := by dsimp [r,t]; ring
      have kk : k 0 = a := by dsimp [k,t]; ring
      simpa only [U,rr,kk] using base))
    (fun n => by
      have ro : r (n+1) < r n := sub_pos.mp ((rgap n).symm ▸ div_pos hL (mul_pos (by norm_num) (tp n)))
      have ko : k n < k (n+1) := sub_pos.mp ((kgap n).symm ▸ div_pos hM (mul_pos (by norm_num) (tp n)))
      have st := step c (rp (n+1)) ro ko
      rw [rgap,kgap] at st
      have z := normalize_step (tp n) hd hQ (mass_nn ..) small st
      have idem : ((128:ℝ)^2)^n = (t n)^14 := by
        change ((128:ℝ)^2)^n = ((2:ℝ)^n)^14
        rw [show (128:ℝ)^2 = 2^14 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm 14 n]
      simpa only [idem,U] using z)
  have lim : Tendsto (fun n : ℕ => Q*(1/128:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Q)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num))
  apply upper_of_zero loc (by positivity)
  apply le_antisymm _ (mass_nn ..)
  apply ge_of_tendsto lim
  filter_upwards with n
  have rr : 3*L/4 ≤ r n := by
    dsimp only [r]; nlinarith [div_nonneg hL.le (tp n).le, mul_nonneg hL.le (one_div_nonneg.mpr (tp n).le)]
  have kk : k n ≤ a+M := by
    dsimp only [k]; nlinarith [mul_nonneg hM.le (one_div_nonneg.mpr (tp n).le)]
  apply (mass_mono loc c (by positivity) rr kk).trans
  have en := est n
  change (128:ℝ)^n*(U n/Q) ≤ 1 at en
  change U n ≤ Q*(1/128:ℝ)^n
  rw [one_div,inv_pow,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have mul := mul_le_mul_of_nonneg_right en hQ.le
  rw [mul_assoc,div_mul_cancel₀ _ hQ.ne',one_mul] at mul
  simpa [mul_comm] using mul

/-- The local upper bound with a coefficient uniform for all functions with
the same nested-level constant. Any upper bound Q for the outer squared mass
can be used, including Q=0. -/
theorem upper_mass_bound (d : ℝ) (hd : 0 < d) :
    ∃ J : ℝ, 0 < J ∧ ∀ {u : Space → ℝ},
    (∀ k : ℝ, LocallyIntegrable (fun p => (max (u p-k) 0)^2)) → nestedLevelEstimate u d →
    ∀ (c : Space) {L a Q : ℝ}, 0 < L → 0 ≤ Q → excessMass u c L a ≤ Q →
    ∀ᵐ p : Space, p ∈ ellipticBall c (3*L/4) → u p ≤ a+J*Real.sqrt (Q/L^5) := by
  let J := Real.sqrt (Real.sqrt (2^55*d^5))
  have nd : 0 < (2:ℝ)^55*d^5 := by positivity
  have pos : 0 < J := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr nd)
  have fourth : J^4 = 2^55*d^5 := by
    rw [show J^4 = (J^2)^2 by ring]
    simp only [J,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt nd.le]
  refine ⟨J,pos,?_⟩
  intro u loc step c L a Q hL hQ base
  rcases hQ.eq_or_lt with hz | hq
  · have eq : excessMass u c (3*L/4) a = 0 := by
      apply le_antisymm _ (mass_nn ..)
      exact (mass_mono loc c (by positivity) (by linarith : 3*L/4 ≤ L) le_rfl).trans (base.trans_eq hz.symm)
    simpa [←hz] using upper_of_zero loc (by positivity : 0 < 3*L/4) eq
  · have small : (2:ℝ)^55*d^5*Q^2 = L^10*(J*Real.sqrt (Q/L^5))^4 := by
      rw [mul_pow,fourth,show (Real.sqrt (Q/L^5))^4 = ((Real.sqrt (Q/L^5))^2)^2 by ring,
        Real.sq_sqrt (div_nonneg hq.le (pow_nonneg hL.le 5))]
      field_simp [hL.ne']; ring
    exact upper_bound_of_nested_levels hd loc step c hL (mul_pos pos (Real.sqrt_pos.mpr (div_pos hq (pow_pos hL _))))
      hq base small.le

end
end Ericksen.Plane.RadialLift
