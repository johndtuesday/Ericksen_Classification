import Ericksen.LeafExteriorCalculus
import Ericksen.PathSubstitution
import Ericksen.VolterraPaths
namespace Ericksen.OneTwist
open Set Filter Topology Metric MeasureTheory Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Projection onto the constant-time plane. -/
def leafHorizontal : V →L[ℝ] V := ContinuousLinearMap.id ℝ V-
  (ContinuousLinearMap.proj (0 : Fin 3) : V →L[ℝ] ℝ).smulRight (basisVector 0)

/-- The projection preserves every direction tangent to a time slice. -/
theorem leaf_horizontal_tangent {A : V} (h : A 0=0) : leafHorizontal A=A := by
  change A-A 0 • basisVector 0=A;rw [h,zero_smul,sub_zero]

/-- Continuous path of linear directions keeping the time component fixed
and scaling both transverse components by the radial parameter. -/
def leafRayLinear : V →L[ℝ] Arc V :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun v=>⟨fun s=>v+((s:ℝ)-1) • leafHorizontal v,by fun_prop⟩
    map_add':=by intro v w;ext s i; simp [smul_add];abel
    map_smul':=by intro c v;ext s i;change c*v i+((s:ℝ)-1)*(leafHorizontal (c • v) i)=c*(v i+((s:ℝ)-1)*leafHorizontal v i);rw [map_smul];change c*v i+((s:ℝ)-1)*(c*leafHorizontal v i)=_;ring }

/-- A family of radial segments on the time slice through the endpoint y.
All slices use the same two transverse coordinates as their origin. -/
def leafRay (z y : V) : Arc V := constantArc z+leafRayLinear (y-z)

/-- Pointwise reading and endpoint derivative of the family of radial paths. -/
theorem leaf_ray_calculus (z y : V) :
    HasFDerivAt (leafRay z) leafRayLinear y ∧
    ∀ s : UnitTime,leafRay z y s=y+((s:ℝ)-1) • leafHorizontal (y-z) := by
  refine ⟨(leafRayLinear.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)).const_add _,?_⟩
  intro s;change z+((y-z)+_)=_;abel

/-- The slice ray stays in the same Cartesian ball about the marked point. -/
theorem leaf_ray_mem_ball {z y : V} {r : ℝ} (hr : 0<r) (hy : y∈ball z r) (s : UnitTime) :
    leafRay z y s∈ball z r := by
  rw [(leaf_ray_calculus z y).2]
  have comp:= (dist_pi_lt_iff hr).mp hy
  apply (dist_pi_lt_iff hr).mpr;intro i
  change dist (y i+((s:ℝ)-1)*((y i-z i)-(y 0-z 0)*basisVector 0 i)) (z i)<r
  by_cases h : i=0
  · subst i;simpa [basisVector] using comp 0
  simp only [basisVector,if_neg h,mul_zero,sub_zero,Real.dist_eq]
  rw [show y i+((s:ℝ)-1)*(y i-z i)-z i=(s:ℝ)*(y i-z i) by ring,abs_mul,abs_of_nonneg s.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt (comp i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration over the unit parameter is continuous linear in the path. -/
def leafPathMean : Arc E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (⟨1,by simp⟩ : UnitTime)).comp volterra

/-- The Banach-space mean agrees with the ordinary interval integral. -/
theorem leaf_path_mean_integral (g : Arc E) :
    leafPathMean g=∫ t in (0:ℝ)..1,g (clampTime t) := rfl

/-- A smooth one-form germ admits a smooth, compactly supported extension
that agrees as a covector field on a neighborhood, including its derivatives. -/
theorem leaf_form_cutoff {a : LeafForm} {z : V} (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y) :
    ∃ b : LeafForm,ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b =ᶠ[𝓝 z] a := by
  obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp sm
  let cut : ContDiffBump z:=⟨r/4,r/2,by positivity,by linarith⟩
  let b:=fun x=>cut x • a x
  refine ⟨b,contDiff_iff_contDiffAt.mpr ?_,cut.hasCompactSupport.smul_right,?_⟩
  · intro y;by_cases h : y∈ball z r
    · exact cut.contDiffAt.smul (sub h)
    · have away : y∉tsupport (cut : V → ℝ) := by
        rw [cut.tsupport_eq];exact fun k=>h ((closedBall_subset_ball (by dsimp [cut];linarith : cut.rOut<r)) k)
      apply (contDiffAt_const (c:=(0:V →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp away] with x hx
      change cut x • a x=0;rw [show cut x=0 from hx,zero_smul]
  filter_upwards [cut.eventuallyEq_one] with x hx
  change cut x • a x=a x;rw [show cut x=1 from hx,one_smul]
end
end Ericksen.OneTwist
