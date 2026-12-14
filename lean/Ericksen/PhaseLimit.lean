import Ericksen.PhaseSymbol
import Mathlib.Analysis.Analytic.Uniqueness

namespace Ericksen.Phase
open Filter Topology Matrix
open scoped ContDiff
noncomputable section

/-- Cartesian linear functional on a unit circle. -/
def harmonic (a b t : ℝ) := a * Real.cos t + b * Real.sin t

def speedWave (a b c d M L : ℝ) (z : P) :=
  harmonic a b (M*z 1 + L*z 0) - harmonic c d (z 1)

def affinePhase (v : ℝ) (H : Sym) (e z : P) : P :=
  ![v*(H 0*z 0 + H 1*z 1)+e 0, v*(H 1*z 0 + H 2*z 1)+e 1]

private lemma harmonic_zero {a b : ℝ} (h : ∀ t, harmonic a b t = 0) : a = 0 ∧ b = 0 := by
  exact ⟨by simpa [harmonic] using h 0, by simpa [harmonic] using h (Real.pi/2)⟩

private lemma harmonic_deriv (a b k t : ℝ) :
    HasDerivAt (fun s => harmonic a b (k*s)) (harmonic (k*b) (-k*a) (k*t)) t := by
  convert (((Real.hasDerivAt_cos (k*t)).const_mul a).add
    ((Real.hasDerivAt_sin (k*t)).const_mul b)).comp t ((hasDerivAt_id t).const_mul k) using 1
  unfold harmonic; ring

/-- Cartesian speed gradients cannot cancel on a nonaffine logarithmic cylinder.
The angular multiplier may be negative. -/
theorem speedWave_rigid (a b c d M L : ℝ) (hM : M ≠ 0)
    (nonaff : L ≠ 0 ∨ M^2 ≠ 1) (h : ∀ z, speedWave a b c d M L z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have agree (l t : ℝ) : harmonic a b (M*t+L*l) = harmonic c d t := by
    exact sub_eq_zero.mp (h ![l,t])
  have vanish : ∀ t, harmonic a b t = 0 := by
    rcases nonaff with spin | freq
    · have eq (s : ℝ) : harmonic a b s = harmonic c d 0 := by
        simpa [show L*(s/L)=s by field_simp] using agree (s/L) 0
      have opp := eq Real.pi
      have orig := eq 0
      simp [harmonic] at opp orig
      exact fun s => (eq s).trans (by simp [harmonic]; linarith)
    · have eq : (fun t => harmonic a b (M*t)) = (fun t => harmonic c d (1*t)) := by
        funext t; simpa using agree 0 t
      have diff {a b c d : ℝ} (p : (fun t => harmonic a b (M*t)) = (fun t => harmonic c d (1*t))) :
          (fun t => harmonic (M*b) (-M*a) (M*t)) = (fun t => harmonic (1*d) (-1*c) (1*t)) := by
        funext t
        exact (harmonic_deriv a b M t).deriv.symm.trans
          ((congrArg (fun f : ℝ → ℝ => deriv f t) p).trans (harmonic_deriv c d 1 t).deriv)
      have twice := diff (diff eq)
      intro t
      have h₁ := congrFun eq (t/M)
      have h₂ := congrFun twice (t/M)
      simp [show M*(t/M)=t by field_simp,harmonic] at h₁ h₂
      have zero : (M^2-1)*harmonic a b t = 0 := by unfold harmonic; linear_combination -h₁-h₂
      exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr freq)
  obtain ⟨ha,hb⟩ := harmonic_zero vanish
  exact ⟨ha,hb,harmonic_zero (fun t => (agree 0 t).symm.trans (vanish _))⟩

/-- A scalar polynomial of degree at most two with zero limit at minus infinity
vanishes identically, including its constant term. -/
theorem quadratic_atBot {a b c : ℝ}
    (h : Tendsto (fun x : ℝ => a*x^2+b*x+c) atBot (𝓝 0)) : a=0 ∧ b=0 ∧ c=0 := by
  let f (x : ℝ) := a*x^2+b*x+c
  have shifted (s : ℝ) : Tendsto (fun x : ℝ => f (x+s)) atBot (𝓝 0) :=
    h.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  have second := ((shifted 2).sub (shifted 1)).sub ((shifted 1).sub h)
  have eq : (fun x : ℝ => f (x+2)-f (x+1)-(f (x+1)-f x)) = fun _ => 2*a := by
    funext x; unfold f; ring
  change Tendsto (fun x => f (x+2)-f (x+1)-(f (x+1)-f x)) _ _ at second
  rw [eq] at second
  have a0 : a = 0 := by have w := tendsto_nhds_unique tendsto_const_nhds second; linarith
  subst a; simp at h
  have dif := (shifted 1).sub (shifted 0)
  have eq' : (fun x : ℝ => f (x+1)-f (x+0)) = fun _ => b := by funext x; unfold f; ring
  change Tendsto (fun x => f (x+1)-f (x+0)) _ _ at dif
  rw [eq'] at dif
  have b0 : b = 0 := by have w := tendsto_nhds_unique tendsto_const_nhds dif; linarith
  subst b; simp at h
  exact ⟨rfl,rfl,h⟩

private lemma wave_decay (a b c d M L t : ℝ) :
    Tendsto (fun l : ℝ => Real.exp l * speedWave a b c d M L ![l,t]) atBot (𝓝 0) := by
  apply Real.tendsto_exp_atBot.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := |a|+|b|+(|c|+|d|))
  apply Eventually.of_forall
  intro l
  have bound (p q s : ℝ) : |harmonic p q s| ≤ |p|+|q| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg p))
      (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) (abs_nonneg q))
  change |harmonic a b _ - harmonic c d _| ≤ _
  exact (abs_sub _ _).trans (add_le_add (bound ..) (bound ..))

private lemma quadratic_slice (Q H : Sym) (v : ℝ) (e : P) (t : ℝ) :
    ∃ a b c : ℝ, ∀ l : ℝ, quad Q (affinePhase v H e ![l,t]) = a*l^2+b*l+c := by
  let x := v*H 0
  let y := v*H 1
  let u := v*H 1*t+e 0
  let w := v*H 2*t+e 1
  refine ⟨Q 0*x^2+2*Q 1*x*y+Q 2*y^2,
    2*(Q 0*x*u+Q 1*(x*w+y*u)+Q 2*y*w),Q 0*u^2+2*Q 1*u*w+Q 2*w^2,?_⟩
  intro l; simp [quad,affinePhase,x,y,u,w]; ring

/-- Local comparison of the normalized Schur expression and the Cartesian speed
variation forces the reciprocal amplitude ratio and the quadratic polynomial to vanish. -/
theorem schur_speed_rigidity (Q H : Sym) (e p : P) (v C r a b c d M L : ℝ)
    (hM : M ≠ 0) (nonaff : L ≠ 0 ∨ M^2 ≠ 1)
    (variation : ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0))
    (localEq : (fun z => quad Q (affinePhase v H e z)) =ᶠ[𝓝 p]
      fun z => Real.exp (z 0)^2*(C+r*(Real.exp (z 0)*speedWave a b c d M L z))) :
    r=0 ∧ C=0 ∧ ∀ z, quad Q (affinePhase v H e z)=0 := by
  classical
  have cd (i : Fin 2) : ContDiff ℝ ω (fun z : P => z i) := contDiff_apply ℝ ℝ i
  have analytic₁ : ContDiff ℝ ω (fun z => quad Q (affinePhase v H e z)) := by
    simp [quad,affinePhase]; repeat first | apply ContDiff.add | apply ContDiff.mul | apply ContDiff.pow | apply contDiff_const | exact cd _
  have analytic₂ : ContDiff ℝ ω (fun z : P => Real.exp (z 0)^2*(C+r*(Real.exp (z 0)*speedWave a b c d M L z))) := by
    have cm (t : ℝ) {f : P → ℝ} (h : ContDiff ℝ ω f) : ContDiff ℝ ω (fun z => t*f z) := contDiff_const.mul h
    have phase := (cm M (cd 1)).add (cm L (cd 0))
    have h := ((cm a phase.cos).add (cm b phase.sin)).sub
      ((cm c (cd 1).cos).add (cm d (cd 1).sin))
    exact (((cd 0).exp).pow 2).mul (contDiff_const.add (cm r (((cd 0).exp).mul h)))
  have allEq := analytic₁.analyticOnNhd.eq_of_eventuallyEq analytic₂.analyticOnNhd localEq
  have decay (t : ℝ) := wave_decay a b c d M L t
  have null (z : P) : quad Q (affinePhase v H e z)=0 := by
    obtain ⟨A,B,D,poly⟩ := quadratic_slice Q H v e (z 1)
    have limit := (Real.tendsto_exp_atBot.pow 2).mul ((decay (z 1)).const_mul r |>.const_add C)
    have limit' : Tendsto (fun x : ℝ => A*x^2+B*x+D) atBot (𝓝 0) := by
      convert limit using 1
      · funext x; rw [← poly,congrFun allEq ![x,z 1]]; rfl
      · simp
    obtain ⟨hA,hB,hD⟩ := quadratic_atBot limit'
    simpa [hA,hB,hD, show (![z 0,z 1] : P) = z by ext i; fin_cases i <;> rfl] using poly (z 0)
  have vanish (z : P) : C+r*(Real.exp (z 0)*speedWave a b c d M L z)=0 :=
    (mul_eq_zero.mp ((congrFun allEq z).symm.trans (null z))).resolve_left (pow_ne_zero _ (Real.exp_ne_zero _))
  have hC : C=0 := by
    have lim := (decay 0).const_mul r |>.const_add C
    have eq : (fun l : ℝ => C+r*(Real.exp l*speedWave a b c d M L ![l,0])) = fun _ => 0 :=
      funext (fun l => vanish ![l,0])
    rw [eq] at lim
    simpa using tendsto_nhds_unique lim tendsto_const_nhds
  refine ⟨?_,hC,null⟩
  by_cases hr : r=0
  · exact hr
  exfalso
  apply variation (speedWave_rigid a b c d M L hM nonaff ?_)
  intro z; simpa [hC,hr,Real.exp_ne_zero] using vanish z

end
end Ericksen.Phase
