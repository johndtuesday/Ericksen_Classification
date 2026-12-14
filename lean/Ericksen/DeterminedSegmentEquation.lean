import Mathlib.Analysis.Calculus.Deriv.Mul
import Ericksen.MarkedStatePaths
import Ericksen.PolynomialPathReadings
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory MvPolynomial
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The determined polynomial equations in ordinary coordinates. Each scalar
component is differentiable and its actual Fréchet derivative in every
displacement is the indicated linear combination of polynomial rates. -/
def netPolynomialLaw (P : ι → κ → MvPolynomial κ ℝ) (S : (ι→ℝ) → κ→ℝ) (y : ι→ℝ) : Prop :=
  ∀ k,DifferentiableAt ℝ (fun x=>S x k) y ∧
    ∀ h,fderiv ℝ (fun x=>S x k) y h=∑ i,h i*eval (S y) (P i k)

/-- The physical increment along every sufficiently short segment satisfies
the integral equation in continuous path space, with its actual initial value. -/
theorem net_determined_path_eq {P : ι → κ → MvPolynomial κ ℝ} {S : (ι→ℝ) → κ→ℝ} {z : ι→ℝ}
    (law : ∀ᶠ y in 𝓝 z,netPolynomialLaw P S y) :
    let W := fun h k=>netMarkedPath (fun y=>S y k) z h
    ∀ᶠ h in 𝓝 0,W h=∑ i,h i • (fun k=>netPrimitive (netPathPolynomial (P i k) (S z) (W h))) := by
  classical
  intro W
  have readings (k) := net_marked_path_eq (law.mono fun _ hv=>(hv k).1.continuousAt)
  filter_upwards [net_segment_near law,eventually_all.mpr readings] with h onSegment recover
  funext k; apply ContinuousMap.ext; intro t
  let A (i : ι) := netPathPolynomial (P i k) (S z) (W h)
  let r (i : ι) (s : ℝ) := h i*netPathExtend (A i) s
  have ct (i) : Continuous (r i) :=
    continuous_const.mul ((A i).continuous.comp continuous_projIcc)
  have ode (s : ℝ) (hs : s∈uIcc (0:ℝ) t.val) :
      HasDerivAt (fun s : ℝ=>S (z+s • h) k) (∑ i,r i s) s := by
    rw [uIcc_of_le t.property.1] at hs
    let u : unitInterval := ⟨s,hs.1,hs.2.trans t.property.2⟩
    have jet := onSegment u k
    have dx : HasDerivAt (fun s : ℝ=>z+s • h) h s := by simpa using ((hasDerivAt_id s).smul_const h).const_add z
    have chain := jet.1.hasFDerivAt.comp_hasDerivAt s dx
    rw [jet.2 h] at chain
    convert chain using 1
    apply Finset.sum_congr rfl; intro i _
    apply congrArg (h i * ·)
    change A i (Set.projIcc 0 1 zero_le_one s)=_
    rw [Set.projIcc_of_mem _ u.property,net_path_polynomial_apply]
    apply congrArg (fun v=>eval v (P i k)); funext j; rw [show W h j u=S (z+s • h) j-S z j from recover j u]; abel
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt ode
    ((continuous_finset_sum _ fun i _=>ct i).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finset_sum (fun i _=>(ct i).intervalIntegrable _ _)] at integral
  simp only [zero_smul,add_zero] at integral
  rw [show W h k t=S (z+(t:ℝ) • h) k-S z k from recover k t,←integral]
  simp [r,net_primitive_apply,A,Finset.sum_apply,intervalIntegral.integral_const_mul]
end
end Ericksen.OneTwist
