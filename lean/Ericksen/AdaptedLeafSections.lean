import Ericksen.CartesianLeafGram

namespace Ericksen.OneTwist
open Filter Set Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The three adapted metric columns are the measured section Gram matrix
with the correct vertical square root in any positive third ruler weight. -/
theorem adapted_leaf_metric_entries (u v Q : V → ℝ) {d : V} (dp : 0<d 2) (x : V) (i j : Fin 3) :
    adaptedLeafMetric u v Q d x (basisVector i) (basisVector j)=
      leafSectionGram (d 0*Real.exp (2*u x)) (d 1*Real.exp (-(2*u x+2*v x)))
        (Real.sqrt (d 2)*Real.exp (v x)) (Q x) i j := by
  have ex : Real.exp (2*v x)=Real.exp (v x)^2 := by rw [two_mul,Real.exp_add,pow_two]
  fin_cases i <;> fin_cases j <;>
    simp [adaptedLeafMetric,leafSectionGram,basisVector,mul_pow,Real.sq_sqrt dp.le,ex] <;> ring

/-- A genuine development of the full adapted metric supplies a measured
screw section on the actual fixed-y slice through every regular mark. No
prior cylindrical or quotient parametrization of that slice is required. -/
theorem developed_leaf_section {u v Q : V → ℝ} {d : V} (F : Chart) (S : Generator 0)
    {z : V} (mem : z∈F.source) (d₂ : 0<d 2)
    (metric : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q d y A B)
    (push : ∀ᶠ y in 𝓝 z,pd 2 (placed F) y=S.field (placed F y))
    (off : S.rotation (S.field (placed F z))≠0) :
    let slice:=leafSlice z
    hasScrewSection (fun w => d 0*Real.exp (2*u (slice w)))
      (fun w => d 1*Real.exp (-(2*u (slice w)+2*v (slice w))))
      (fun w => Real.sqrt (d 2)*Real.exp (v (slice w))) (Q ∘ slice) ![z 0,z 1] := by
  intro slice
  let p : P := ![z 0,z 1]
  let f := placed F ∘ slice
  have mark : slice p=z := leaf_slice_mark z
  have smooth : ContDiffAt ℝ ∞ (placed F) (slice p) := mark ▸ F.smooth.contDiffAt (F.openSource.mem_nhds mem)
  have lim : Tendsto slice (𝓝 p) (𝓝 z) := mark ▸ (leaf_slice_columns z p).1.continuousAt.tendsto
  apply cartesian_leaf_measurements (f:=f) S ((smooth.comp p (leaf_slice_columns z p).1).of_le (by decide))
    (show S.rotation (S.field (f p))≠0 from by simpa only [f,Function.comp_apply,mark] using off)
  have src : ∀ᶠ y in 𝓝 z,y∈F.source := F.openSource.mem_nhds mem
  filter_upwards [lim.eventually (metric.and (push.and src))] with y h
  obtain ⟨agree,motion,membership⟩:=h
  have ds : DifferentiableAt ℝ (placed F) (slice y) := (F.smooth.contDiffAt (F.openSource.mem_nhds membership)).differentiableAt (by decide)
  have base := leaf_slice_columns z y
  have col (i : Fin 2) : fderiv ℝ f y (basisVector i)=pd i.castSucc (placed F) (slice y) := by
    dsimp only [f];rw [fderiv_comp y ds (base.1.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,base.2];rfl
  have allc (i : Fin 3) : cartesianLeafColumn f S y i=pd i (placed F) (slice y) := by
    fin_cases i;exact col 0;exact col 1;exact motion.symm
  intro i j;rw [allc,allc]
  exact (agree (basisVector i) (basisVector j)).trans (adapted_leaf_metric_entries u v Q d₂ (slice y) i j)

/-- Taking the x derivative on the physical slice measures the same
coordinate derivative as in the original three-dimensional chart. -/
theorem partial_leaf_slice (z : V) (p : P) {f : V → ℝ} (df : DifferentiableAt ℝ f (leafSlice z p)) (i : Fin 2) :
    partial₂ i (f ∘ leafSlice z) p=pd i.castSucc f (leafSlice z p) := by
  unfold partial₂;rw [fderiv_comp p df ((leaf_slice_columns z p).1.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply,(leaf_slice_columns z p).2];rfl
end
end Ericksen.OneTwist
