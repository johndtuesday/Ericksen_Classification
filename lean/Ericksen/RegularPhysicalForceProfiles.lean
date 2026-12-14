import Ericksen.SixTestBasicPressures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Joint local data in a *specified* physical invariant coordinate.
Both invariants, its principal value, and both row divergences share that
coordinate, with one-variable profiles smooth at the marked value. -/
def physicalForceProfileGerm (c : Chart) (j : Fin 2) (z : V) : Prop :=
  let I := fun (i : Fin 2) y => tracePair (spatialB c y) i
  let u := I j
  invariantGradient u z ≠ 0 ∧
    ∃ (H : Fin 2 → ℝ → ℝ) (D f g : ℝ → ℝ), (∀ i, ContDiffAt ℝ ∞ (H i) (u z)) ∧
      ContDiffAt ℝ ∞ D (u z) ∧ ContDiffAt ℝ ∞ f (u z) ∧ ContDiffAt ℝ ∞ g (u z) ∧
      0 < D (u z) ∧ ∀ᶠ y in 𝓝 z, (∀ i, I i y = H i (u y)) ∧
        (spatialB c y).mulVec (invariantGradient u y) = D (u y) • invariantGradient u y ∧
        divergence (spatialB c) y = f (u y) • invariantGradient u y ∧
        divergence (fun x => (spatialB c x).adjugate) y = g (u y) • invariantGradient u y

/-- The actual two basic forces are normal and have smooth coefficients
in the same invariant that parametrizes the eigenvalue. This construction
starts with all six real pressure germs and works for either invariant. -/
theorem six_test_joint_force_profiles {c : Chart} {o : V} {r : ℝ} (ball : regularSixTestBall c o r) :
    ∃ j : Fin 2, ∀ z ∈ Metric.ball o r, physicalForceProfileGerm c j z := by
  let I := fun (i : Fin 2) y => tracePair (spatialB c y) i
  obtain ⟨j,all⟩ := six_test_principal_profile ball
  obtain ⟨p,bals⟩ := ball.2.2.2.1
  let u := I j
  refine ⟨j,?_⟩; intro z hz
  have tgt := ball.2.1 hz
  have vol : ∀ᶠ y in 𝓝 z, (spatialB c y).det = 1 :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun y hy => ball.2.2.1 y hy
  obtain ⟨reg,D,H,sd,sh,law⟩ := all z hz
  have su : ContDiffAt ℝ ∞ u z := (contDiffAt_pi.mp (tracePair_smooth c z tgt)) j
  have eqs := law.mono fun y h => And.intro (fun i => (h i).1) (h j).2
  obtain ⟨P,Q,sp,sq,eq⟩ := physical_linear_pressure_profiles tgt (bals z hz) vol j H D reg sh sd eqs
  have dp := gradient_of_profile_germ su sp (eq.mono fun _ h => h.1)
  have dq := gradient_of_profile_germ su sq (eq.mono fun _ h => h.2)
  have smooth {h : ℝ → ℝ} (a : ContDiffAt ℝ ∞ h (u z)) : ContDiffAt ℝ ∞ (deriv h) (u z) :=
    (a.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  refine ⟨reg,H,D,fun t => deriv P t / 2,fun t => -(deriv Q t) / 2,sh,sd,
    (smooth sp).div_const _,(smooth sq).neg.div_const _,physical_principal_value_positive tgt reg eqs.self_of_nhds.2,?_⟩
  filter_upwards [eqs, dp, dq, bals z hz 0, bals z hz 1, c.openTarget.mem_nhds tgt] with y h pp qq b0 b1 hy
  have scaled (a : ℝ) (T : V → Mat) (dt : ∀ i k, DifferentiableAt ℝ (fun x => T x i k) y)
      (E : V → Mat) (e : ∀ x, E x = a • T x) : divergence E y = a • divergence T y := by
    rw [funext e]; exact constant_stress_force a dt
  have h0 := scaled 2 (spatialB c) (fun i k => (strain_entries_smooth c y hy i k).1.differentiableAt (by simp))
    _ (fun x => (linear_trial_tensors c x).1)
  have h1 := scaled (-2) (fun x => (spatialB c x).adjugate) (fun i k => (strain_entries_smooth c y hy i k).2.differentiableAt (by simp))
    _ (fun x => (linear_trial_tensors c x).2)
  have pos := h0.symm.trans ((funext b0.2).trans pp)
  have neg := h1.symm.trans ((funext b1.2).trans qq)
  refine ⟨h.1,h.2,?_,?_⟩
  · ext i; have a := congrFun pos i
    change 2 * _ = _ * _ at a
    change _ = _ / 2 * _
    linarith
  · ext i; have a := congrFun neg i
    change -2 * _ = _ * _ at a
    change _ = -_ / 2 * _
    linarith

/-- The two divergence profiles of (9.2), in the exact quantifier order
of the archived regular-ball obligation. -/
theorem regular_basic_force_profiles {c : Chart} {o : V} {r : ℝ} (ball : regularSixTestBall c o r) :
    let I := fun (i : Fin 2) y => tracePair (spatialB c y) i
    ∃ j : Fin 2, ∀ z ∈ Metric.ball o r, invariantGradient (I j) z ≠ 0 ∧
      ∃ p q : ℝ → ℝ, ContDiffAt ℝ ∞ p (I j z) ∧ ContDiffAt ℝ ∞ q (I j z) ∧
        ∀ᶠ y in 𝓝 z, divergence (spatialB c) y = p (I j y) • invariantGradient (I j) y ∧
          divergence (fun y => (spatialB c y).adjugate) y = q (I j y) • invariantGradient (I j) y := by
  intro I
  obtain ⟨j,all⟩ := six_test_joint_force_profiles ball
  refine ⟨j,?_⟩; intro z hz
  obtain ⟨reg,_,_,f,g,_,_,sf,sg,_,law⟩ := all z hz
  exact ⟨reg,f,g,sf,sg,law.mono fun _ h => h.2.2⟩

end
end Ericksen.Variable
