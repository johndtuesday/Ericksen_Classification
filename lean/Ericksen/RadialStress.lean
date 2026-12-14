import Ericksen.Statement
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix

/-- Squared distance from the current Cartesian z-axis. -/
def radiusSq (y : V) : ℝ := y 0 * y 0 + y 1 * y 1

/-- Cartesian symmetric stress with radial, circumferential and axial normal
components t+u*d, t and z, and circumferential–axial shear √u*s, where u=r². -/
def cylindricalStress (t d s z : ℝ → ℝ) (y : V) : Mat :=
  let u := radiusSq y
  !![t u + d u * y 0 * y 0, d u * y 0 * y 1, -(s u * y 1);
     d u * y 0 * y 1, t u + d u * y 1 * y 1, s u * y 0;
     -(s u * y 1), s u * y 0, z u]

private abbrev πc (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
private def radLin (y : V) : V →L[ℝ] ℝ :=
  (y 0 • πc 0 + y 0 • πc 0) + (y 1 • πc 1 + y 1 • πc 1)

private lemma radHD (y : V) : HasFDerivAt radiusSq (radLin y) y :=
  (((πc 0).hasFDerivAt.mul (πc 0).hasFDerivAt).add
   ((πc 1).hasFDerivAt.mul (πc 1).hasFDerivAt))

private lemma profileHD (f : ℝ → ℝ) (y : V) (hf : DifferentiableAt ℝ f (radiusSq y)) :
    HasFDerivAt (fun q => f (radiusSq q)) (deriv f (radiusSq y) • radLin y) y := by
  exact hf.hasDerivAt.comp_hasFDerivAt y (radHD y)

private lemma radEval (y : V) (i : Fin 3) :
    radLin y (basisVector i) = 2 * (![y 0, y 1, 0] : V) i := by
  fin_cases i <;> simp [radLin, πc, basisVector] <;> ring

/-- Cartesian divergence, including differentiation of the rotating frame. -/
theorem cylindricalStress_divergence (t d s z : ℝ → ℝ) (y : V)
    (ht : DifferentiableAt ℝ t (radiusSq y)) (hd : DifferentiableAt ℝ d (radiusSq y))
    (hs : DifferentiableAt ℝ s (radiusSq y)) (hz : DifferentiableAt ℝ z (radiusSq y)) :
    divergence (cylindricalStress t d s z) y =
      (2 * deriv t (radiusSq y) + 2 * radiusSq y * deriv d (radiusSq y) + 3 * d (radiusSq y)) •
        ![y 0, y 1, 0] := by
  have T := profileHD t y ht
  have D := profileHD d y hd
  have S := profileHD s y hs
  have Z := profileHD z y hz
  have x := (πc 0).hasFDerivAt (x := y)
  have v := (πc 1).hasFDerivAt (x := y)
  have h00 := (T.add ((D.mul x).mul x)).fderiv
  have h01 := ((D.mul x).mul v).fderiv
  have h11 := (T.add ((D.mul v).mul v)).fderiv
  have h02 := (S.mul v).neg.fderiv
  have h12 := (S.mul x).fderiv
  have h22 := Z.fderiv
  change fderiv ℝ (fun q => t (radiusSq q) + d (radiusSq q)*q 0*q 0) y = _ at h00
  change fderiv ℝ (fun q => d (radiusSq q)*q 0*q 1) y = _ at h01
  change fderiv ℝ (fun q => t (radiusSq q) + d (radiusSq q)*q 1*q 1) y = _ at h11
  change fderiv ℝ (fun q => -(s (radiusSq q)*q 1)) y = _ at h02
  change fderiv ℝ (fun q => s (radiusSq q)*q 0) y = _ at h12
  funext i
  fin_cases i <;>
    simp [divergence, Fin.sum_univ_three, cylindricalStress, h00, h01, h11, h02, h12, h22,
      radLin, πc, basisVector, Pi.smul_apply, smul_eq_mul] <;>
    simp [radiusSq] <;> ring

theorem cylindricalStress_rows (t d s z : ℝ → ℝ) (y : V)
    (ht : DifferentiableAt ℝ t (radiusSq y)) (hd : DifferentiableAt ℝ d (radiusSq y))
    (hs : DifferentiableAt ℝ s (radiusSq y)) (hz : DifferentiableAt ℝ z (radiusSq y))
    (i : Fin 3) : DifferentiableAt ℝ (fun q => cylindricalStress t d s z q i) y := by
  have r := (radHD y).differentiableAt
  have T := ht.comp y r
  have D := hd.comp y r
  have S := hs.comp y r
  have X := (πc 0).differentiableAt (x := y)
  have Y := (πc 1).differentiableAt (x := y)
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact T.add ((D.mul X).mul X)
  · exact (D.mul X).mul Y
  · exact (S.mul Y).neg
  · exact (D.mul X).mul Y
  · exact T.add ((D.mul Y).mul Y)
  · exact S.mul X
  · exact (S.mul Y).neg
  · exact S.mul X
  · exact hz.comp y r

/-- Local FTC only requires continuity near the squared radius being used. -/
theorem primitiveNear (f : ℝ → ℝ) (u : ℝ) (hf : ∀ᶠ v in 𝓝 u, ContinuousAt f v) :
    ∃ P : ℝ → ℝ, ∀ᶠ v in 𝓝 u, HasDerivAt P (f v) v := by
  obtain ⟨a,b,hu,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds hf
  let g : ℝ → ℝ := fun x => f (projIcc a b (hu.1.trans hu.2) x)
  have h : ContinuousOn f (Icc a b) := fun x hx => (hs hx).continuousWithinAt
  have hg : Continuous g := h.restrict.comp continuous_projIcc
  refine ⟨fun x => ∫ v in u..x, g v, ?_⟩
  filter_upwards [hn] with x hx
  have val : g x = f x := congrArg f (congrArg Subtype.val (projIcc_of_mem (h := hu.1.trans hu.2) hx))
  simpa only [val] using (hg.integral_hasStrictDerivAt u x).hasDerivAt

/-- A pressure germ for an actual elastic stress agreeing in Cartesian space
with the cylindrical tensor. Each law may use its own interval and profiles. -/
theorem cylindricalStress_pressure (T : V → Mat) (y₀ : V) (t d s z : ℝ → ℝ)
    (heq : T =ᶠ[𝓝 y₀] cylindricalStress t d s z)
    (h : ∀ᶠ u in 𝓝 (radiusSq y₀), DifferentiableAt ℝ t u ∧ DifferentiableAt ℝ d u ∧
      DifferentiableAt ℝ s u ∧ DifferentiableAt ℝ z u) :
    ∃ p : V → ℝ, ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ p y ∧
      ∀ i, divergence T y i = fderiv ℝ p y (basisVector i) := by
  obtain ⟨P,hP⟩ := primitiveNear d (radiusSq y₀) (h.mono fun _ hu => hu.2.1.continuousAt)
  let A := fun u => t u + u * d u + P u / 2
  refine ⟨fun y => A (radiusSq y), ?_⟩
  have rc := (radHD y₀).continuousAt
  filter_upwards [rc h, rc hP, eventually_eventually_nhds.mpr heq] with y hy hp he
  obtain ⟨ht,hd,hs,hz⟩ := hy
  change HasDerivAt P (d (radiusSq y)) (radiusSq y) at hp
  have ha := (ht.hasDerivAt.add ((hasDerivAt_id (radiusSq y)).mul hd.hasDerivAt)).add (hp.div_const 2)
  have H := ha.comp_hasFDerivAt y (radHD y)
  refine ⟨H.differentiableAt, fun i => ?_⟩
  have eqDiv : divergence T y = divergence (cylindricalStress t d s z) y := by
    funext j
    unfold divergence
    apply Finset.sum_congr rfl
    intro k _
    have eq := he.mono fun q hq => congrArg (fun M : Mat => M j k) hq
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector k)) (Filter.EventuallyEq.fderiv_eq eq)
  rw [eqDiv, cylindricalStress_divergence _ _ _ _ y ht hd hs hz]
  change _ = fderiv ℝ _ y (basisVector i)
  rw [show fderiv ℝ (fun y => A (radiusSq y)) y = _ from H.fderiv]
  simp [radEval, Pi.smul_apply, smul_eq_mul]
  ring

end
end Ericksen.Local
