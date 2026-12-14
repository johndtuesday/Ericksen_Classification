import Ericksen.DevelopedSingleShear
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Ericksen.OneTwist
open Set Filter Topology Metric MeasureTheory Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Vanishing of both partials tangent to the leaves makes a smooth shift
a function only of the original time coordinate on a neighborhood. -/
theorem shift_depends_on_time {P : V → ℝ} {z : V} (reg : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ P y)
    (flat : ∀ᶠ y in 𝓝 z,pd 1 P y=0 ∧ pd 2 P y=0) :
    ∀ᶠ y in 𝓝 z,P y=P ![y 0,z 1,z 2] := by
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp (reg.and flat)
  filter_upwards [ball_mem_nhds z pr] with y hy
  let mask:= fun x : V => (![y 0,x 1,x 2] : V)
  have inside {x} (hx : x∈ball z r) : mask x∈ball z r := by
    apply (dist_pi_lt_iff pr).mpr;intro i;fin_cases i
    · exact (dist_pi_lt_iff pr).mp hy 0
    · exact (dist_pi_lt_iff pr).mp hx 1
    · exact (dist_pi_lt_iff pr).mp hx 2
  let L : V →L[ℝ] V := ContinuousLinearMap.pi (![0,ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 2] : Fin 3 → V →L[ℝ] ℝ)
  have dm (x : V) : HasFDerivAt mask L x := by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    · exact hasFDerivAt_const _ _
    · exact (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).hasFDerivAt
    · exact (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt
  have still (x) (hx : x∈ball z r) : HasFDerivAt (P ∘ mask) (0 : V →L[ℝ] ℝ) x := by
    obtain ⟨d,a,b⟩:=sub (inside hx)
    convert d.hasFDerivAt.comp x (dm x) using 1
    ext1 w
    have ew : L w=w 1 • basisVector 1+w 2 • basisVector 2 := by
      funext i;fin_cases i <;> simp [L,basisVector]
    simp only [ContinuousLinearMap.comp_apply,ew,map_add,map_smul];change 0=w 1*pd 1 P (mask x)+w 2*pd 2 P (mask x)
    rw [a,b];ring
  have eq := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun x hx=>(still x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(still x hx).fderiv)
    hy (mem_ball_self pr)
  have same : mask y=y := by funext i;fin_cases i <;> rfl
  simpa only [Function.comp_apply,same] using eq

/-- A smooth primitive of the removable shift, based at the marked time.
The derivative equality is local in the original three-dimensional variables.
Using a cutoff outside that interval gives a globally smooth coordinate change. -/
theorem leaf_time_primitive {P : V → ℝ} {z : V} (reg : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ P y)
    (flat : ∀ᶠ y in 𝓝 z,pd 1 P y=0 ∧ pd 2 P y=0) :
    ∃ H : ℝ → ℝ,ContDiff ℝ ∞ H ∧ H (z 0)=0 ∧ ∀ᶠ y in 𝓝 z,deriv H (y 0)=P y := by
  let axis:=fun t : ℝ => (![t,z 1,z 2] : V)
  have pt : axis (z 0)=z := by funext i;fin_cases i <;> rfl
  have sm : ContDiff ℝ ∞ axis := by
    apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_id;exact contDiff_const;exact contDiff_const
  have lim : Tendsto axis (𝓝 (z 0)) (𝓝 z) := by simpa only [pt] using (sm.continuous.continuousAt (x:=z 0)).tendsto
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp (lim.eventually reg)
  let cut : ContDiffBump (z 0) := ⟨r/4,r/2,by positivity,by linarith⟩
  let a:=fun t=>cut t*P (axis t)
  have smooth : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr;intro t
    by_cases h : t∈ball (z 0) r
    · have localP : ContDiffAt ℝ ∞ P (axis t) := sub h
      exact cut.contDiffAt.mul (localP.comp t sm.contDiffAt)
    · have away : t∉tsupport (cut : ℝ → ℝ) := by
        rw [cut.tsupport_eq];exact fun mem=>h ((closedBall_subset_ball (by dsimp [cut];linarith : cut.rOut<r)) mem)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp away] with y hy
      change cut y*P (axis y)=0;rw [show cut y=0 from hy,zero_mul]
  let H:=fun t=>∫ s in (z 0)..t,a s
  have prim (t : ℝ) : HasDerivAt H (a t) t := intervalIntegral.integral_hasDerivAt_right
    (smooth.continuous.intervalIntegrable ..) (smooth.continuous.stronglyMeasurableAtFilter _ _) smooth.continuous.continuousAt
  have dh : deriv H=a := funext fun t=>(prim t).deriv
  refine ⟨H,contDiff_infty_iff_deriv.mpr ⟨fun t=>(prim t).differentiableAt,dh ▸ smooth⟩,by simp [H],?_⟩
  have localcut := ((continuous_apply 0 : Continuous (fun x : V=>x 0)).continuousAt (x:=z)).tendsto.eventually cut.eventuallyEq_one
  filter_upwards [localcut,shift_depends_on_time (reg.mono fun _ h=>h.differentiableAt (by decide)) flat] with y cy eq
  rw [dh];change cut (y 0)*P (axis (y 0))=P y;rw [show cut (y 0)=1 from cy,one_mul];exact eq.symm
end
end Ericksen.OneTwist
