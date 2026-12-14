import Ericksen.AnalyticInwardCapture
import Mathlib.Analysis.Analytic.Polynomial
namespace Ericksen.OneTwist
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- A continuous solution of the parameter equation
w(h) = ∑ hᵢ Rᵢ(w(h)) is analytic at zero if the finitely many Banach-space
maps Rᵢ are analytic at zero. Subtracting the constant part of each Rᵢ
makes the derivative of the residual coordinate change the identity. -/
theorem analytic_parameter_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ι → E → E) (an : ∀ i,AnalyticAt ℝ (R i) 0) (w : (ι → ℝ) → E)
    (atZero : w 0=0) (cont : ContinuousAt w 0)
    (law : ∀ᶠ h in 𝓝 0,w h=∑ i,h i • R i (w h)) : AnalyticAt ℝ w 0 := by
  let X := (ι → ℝ) × E
  let first := ContinuousLinearMap.fst ℝ (ι → ℝ) E
  let second := ContinuousLinearMap.snd ℝ (ι → ℝ) E
  let v (i : ι) := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp first
  let g (i : ι) (x : X) := R i x.2-R i 0
  let term (i : ι) (x : X) := v i x • g i x
  have ag (i) : AnalyticAt ℝ (g i) 0 := ((show AnalyticAt ℝ (R i) (second 0) by simpa using an i).comp (second.analyticAt 0)).sub analyticAt_const
  have atTerm (i) : AnalyticAt ℝ (term i) 0 := ((v i).analyticAt 0).smul (ag i)
  have dt (i) : HasFDerivAt (𝕜:=ℝ) (term i) 0 0 := by
    have e := ((v i).hasFDerivAt (x:=0)).smul (ag i).differentiableAt.hasFDerivAt
    have hz : (v i).smulRight (0:E)=0 := by apply ContinuousLinearMap.ext; intro x; exact smul_zero _
    simpa [term,g,hz] using e
  let T (x : X) : X := (x.1,x.2-∑ i,term i x)
  have ana : AnalyticAt ℝ T 0 := (first.analyticAt 0).prod ( (second.analyticAt 0).sub
    (Finset.analyticAt_sum Finset.univ fun i _=>atTerm i))
  have deriv : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap 0 := by
    have sum := HasFDerivAt.sum (u:=Finset.univ) fun i _=>dt i
    have pair := first.hasFDerivAt.prodMk (second.hasFDerivAt.sub sum)
    simp only [Finset.sum_const_zero,sub_zero] at pair
    exact pair
  have strict := ana.contDiffAt.hasStrictFDerivAt' deriv (show 1≤(1:WithTop ℕ∞) by rfl)
  have fix : T 0=0 := by simp [T, term]
  obtain ⟨undo,au,inv⟩ := Ericksen.Plane.CylinderModes.unstable_analytic_inverse
    (ContinuousLinearEquiv.refl ℝ X) ana fix strict
  let data (h : ι → ℝ) : X := (h,∑ i,h i • R i 0)
  have ad : AnalyticAt ℝ data 0 := analyticAt_id.prod (Finset.analyticAt_sum Finset.univ
    fun i _=>((ContinuousLinearMap.proj i : (ι→ℝ) →L[ℝ] ℝ).analyticAt 0).smul analyticAt_const)
  have zeroData : data 0=0 := by simp [data]
  have back : ∀ᶠ x in 𝓝 (0:X),undo (T x)=x := inv.left
  have lim : Tendsto (fun h=>(h,w h)) (𝓝 0) (𝓝 (0:X)) := by
    simpa [atZero] using (continuousAt_id.prodMk cont).tendsto
  apply (second.analyticAt _ |>.comp ((show AnalyticAt ℝ undo (data 0) by rwa [zeroData]).comp ad)).congr
  filter_upwards [lim.eventually back,law] with h hx hw
  have eq : T (h,w h)=data h := by
    apply Prod.ext
    · rfl
    change w h - ∑ i,h i • (R i (w h)-R i 0)=_
    simp only [smul_sub,Finset.sum_sub_distrib]
    change w h-(_-_)=_
    rw [←hw]; abel
  exact congrArg Prod.snd (eq ▸ hx)
end
end Ericksen.OneTwist
