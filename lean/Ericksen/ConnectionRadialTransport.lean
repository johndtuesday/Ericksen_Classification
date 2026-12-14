import Ericksen.RadialDevelopingSystem
import Ericksen.FinitePathSubstitution
import Ericksen.CommutingFrameCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

open MeasureTheory
/-- A Cartesian connection coefficient in the parallel equation
DᵤW = A(u)W. This convention is the negative of the covariant correction. -/
abbrev ParallelCoefficient := V →L[ℝ] (V →L[ℝ] V)

/-- Vanishing curvature of the parallel equation on constant test vectors.
Both directional derivatives and the order of the two compositions are explicit. -/
def parallelSystemFlatAt (A : V→ParallelCoefficient) (x : V) : Prop :=
  ∀ u v w,fderiv ℝ A x u v w+A x v (A x u w)=fderiv ℝ A x v u w+A x u (A x v w)

/-- Coefficient along the segment from z to z+q, including its velocity q. -/
def connectionSegment (A : V→ParallelCoefficient) (s : Continuous A) (z q : V) : Arc (V→L[ℝ]V) :=
  ⟨fun t=>A (z+(t:ℝ) • q) q,by fun_prop⟩

/-- The entire coefficient path depends differentiably on the endpoint
in the uniform norm. The pointwise variation includes the changing velocity. -/
theorem connection_segment_derivative (A : V→ParallelCoefficient) (s : ContDiff ℝ 1 A) (z q : V) :
    DifferentiableAt ℝ (connectionSegment A s.continuous z) q ∧ ∀ h (t : UnitTime),
      fderiv ℝ (connectionSegment A s.continuous z) q h t=
        (t:ℝ) • fderiv ℝ A (z+(t:ℝ) • q) h q + A (z+(t:ℝ) • q) h := by
  let G (p : V×V):=A (z+p.1) p.2
  have sg : ContDiff ℝ 1 G:=(s.comp (contDiff_const.add contDiff_fst)).clm_apply contDiff_snd
  have ds : DifferentiableAt ℝ (connectionSegment A s.continuous z) q :=
    (((Ericksen.Repeated.finite_path_substitution (I:=UnitTime) 1 G sg).comp (radialArgument (D:=V)).contDiff).differentiable le_rfl) q
  refine ⟨ds,?_⟩
  intro h t
  let ev:=ContinuousMap.evalCLM ℝ t (M:=V→L[ℝ]V)
  have comp := HasFDerivAt.comp (𝕜:=ℝ) (f:=connectionSegment A s.continuous z) (g:=(ev : Arc (V→L[ℝ]V) → (V→L[ℝ]V))) (g':=ev) q (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Arc (V→L[ℝ]V)) (F:=V→L[ℝ]V) ev) ds.hasFDerivAt
  have point := ((s.differentiable le_rfl _).hasFDerivAt.comp q
    (((hasFDerivAt_id q).const_smul (t:ℝ)).const_add z)).clm_apply (hasFDerivAt_id q)
  have both := DFunLike.congr_fun (comp.unique point) h
  change _=A (z+(t:ℝ) • q) h+fderiv ℝ A (z+(t:ℝ) • q) ((t:ℝ) • h) q at both
  simpa only [map_smul,ContinuousLinearMap.smul_apply,add_comm] using both

/-- Radial parallel transport of one prescribed vector as a path, before
flatness is imposed. -/
def connectionTransport (A : V→ParallelCoefficient) (s : Continuous A) (z w q : V) : Arc V :=
  transportSolution (connectionSegment A s z q) w

/-- The transported vector depends differentiably on q and satisfies the
inhomogeneous linear integral equation after varying the endpoint by h. -/
theorem transport_endpoint_variation (A : V→ParallelCoefficient) (s : ContDiff ℝ 1 A) (z w q : V) :
    let B:=connectionSegment A s.continuous z
    let U:=connectionTransport A s.continuous z w
    DifferentiableAt ℝ U q ∧ ∀ h,
      fderiv ℝ U q h=transportKernel (B q) (fderiv ℝ U q h)+transportKernel (fderiv ℝ B q h) (U q) := by
  intro B U
  have db:= (connection_segment_derivative A s z q).1
  have du : DifferentiableAt ℝ U q:=(transport_solution_analytic (B q) w).differentiableAt.comp q db
  refine ⟨du,?_⟩
  let K : Arc (V→L[ℝ]V) →L[ℝ] (Arc V→L[ℝ]Arc V) :=
    (ContinuousLinearMap.compL ℝ (Arc V) (Arc V) (Arc V) volterra).comp pathLinearAction
  have law : U=fun x=>constantArc w + K (B x) (U x) := funext fun x=>(transport_solution_iff (B x) w (U x)).mp rfl
  have derivB : DifferentiableAt ℝ B q:=db
  have dk:=HasFDerivAt.comp (𝕜:=ℝ) (f:=B) (g:=(K : Arc (V→L[ℝ]V) → (Arc V→L[ℝ]Arc V))) (g':=K) q (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=Arc (V→L[ℝ]V)) (F:=Arc V→L[ℝ]Arc V) K) derivB.hasFDerivAt
  have d:=HasFDerivAt.const_add (constantArc w) (HasFDerivAt.clm_apply (c:=fun x=>K (B x)) (u:=U) dk du.hasFDerivAt)
  intro h
  exact DFunLike.congr_fun ((congrArg (fun F : V→Arc V=>fderiv ℝ F q) law).trans d.fderiv) h

/-- Uniqueness for the endpoint variation equation on the entire segment,
with an arbitrary forcing path and no smallness assumption. -/
theorem transport_variation_unique (B : Arc (V→L[ℝ]V)) {p q f : Arc V}
    (dp : p=transportKernel B p+f) (dq : q=transportKernel B q+f) : p=q := by
  have eq : (1-transportKernel B) (p-q)=0 := by
    change p-q-transportKernel B (p-q)=0
    rw [map_sub];abel_nf
    linear_combination (norm := abel) dp-dq
  have solve:=DFunLike.congr_fun (Ring.inverse_mul_cancel _ (transport_kernel_unit B)) (p-q)
  change Ring.inverse (1-transportKernel B) ((1-transportKernel B) (p-q))=p-q at solve
  rw [eq,map_zero] at solve
  exact sub_eq_zero.mp solve.symm

end
end Ericksen.Variable
