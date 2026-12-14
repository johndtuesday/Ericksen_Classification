import Ericksen.FlatSegmentVariation
import Ericksen.PrincipalFlowRegularity

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A C¹ germ of connection coefficients has a globally C¹ representative.
The cutoff is used only to define paths in a Banach space. -/
theorem parallel_coefficient_cutoff {A : V→ParallelCoefficient} {z : V} (s : ContDiffAt ℝ 1 A z) :
    ∃ B : V→ParallelCoefficient,ContDiff ℝ 1 B ∧ B =ᶠ[𝓝 z] A := by
  obtain ⟨r,hr,inside⟩:=Metric.mem_nhds_iff.mp (s.eventually (by decide))
  let b : ContDiffBump z:=⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun y=>b y • A y,contDiff_iff_contDiffAt.mpr (fun y=>?_),?_⟩
  · by_cases mem : y∈Metric.ball z r
    · exact b.contDiff.contDiffAt.smul (inside mem)
    · have lt : r/2<dist y z:=by have h:=not_lt.mp (fun a=>mem (Metric.mem_ball.mpr a));linarith
      apply (contDiffAt_const (c:=(0:ParallelCoefficient))).congr_of_eventuallyEq
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds lt)] with x hx
      rw [b.zero_of_le_dist (show b.rOut≤dist x z from hx.le)]
      ext u v j;exact zero_mul _
  · filter_upwards [b.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self b.rIn_pos)] with y h
    simp [show b y=1 from h]

/-- A parallel solution inherits all finite orders of regularity at the
mark from the coefficient, using the full differential equation. -/
theorem smooth_of_parallel_equation {A : V→ParallelCoefficient} {U : V→V} {z : V}
    (s : ContDiffAt ℝ ∞ A z)
    (law : ∀ᶠ y in 𝓝 z,HasFDerivAt U ((A y).flip (U y)) y) : ContDiffAt ℝ ∞ U z := by
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    obtain ⟨N,sub,op,mem⟩:=mem_nhds_iff.mp law
    exact contDiffAt_zero.mpr ⟨N,op.mem_nhds mem,fun y hy=>(sub hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨_,Filter.eventually_iff_exists_mem.mp law,?_⟩
    exact ((ContinuousLinearMap.flipₗᵢ ℝ V V V).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z (contDiffAt_infty.mp s n)).clm_apply ih

/-- A flat smooth Cartesian connection has a parallel section with any
prescribed vector at the mark. Only local flatness is assumed. -/
theorem local_flat_parallel_section {A : V→ParallelCoefficient} {z : V} (s : ContDiffAt ℝ ∞ A z)
    (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y) (w : V) :
    ∃ U : V→V,U z=w ∧ ContDiffAt ℝ ∞ U z ∧
      ∀ᶠ y in 𝓝 z,HasFDerivAt U ((A y).flip (U y)) y := by
  obtain ⟨B,sB,eq⟩:=parallel_coefficient_cutoff (contDiffAt_infty.mp s 1)
  have fb : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt B y := by
    filter_upwards [eq,eq.fderiv (𝕜:=ℝ),flat] with y same ds h
    simpa only [parallelSystemFlatAt,same,ds] using h
  let P (q : V):=connectionTransport B sB.continuous z w q (1:UnitTime)
  let U (y : V):=P (y-z)
  have seg := net_segment_near fb
  have shift : Tendsto (fun y : V=>y-z) (𝓝 z) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuous_id.sub (continuous_const (y:=z))).continuousAt (x:=z) |>.tendsto
  have law : ∀ᶠ y in 𝓝 z,HasFDerivAt U ((A y).flip (U y)) y := by
    filter_upwards [shift.eventually seg,eq] with y along same
    obtain ⟨dp,read⟩:=flat_segment_endpoint B sB z w (y-z) along
    have d:=dp.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
    apply d.congr_fderiv
    ext1 h
    change fderiv ℝ P (y-z) h=A y h (U y)
    simpa only [P,U,add_sub_cancel,same] using (read h)
  have base : U z=w := by
    have zero : connectionSegment B sB.continuous z 0=0 := by ext t u j;simp [connectionSegment]
    have id : connectionTransport B sB.continuous z w 0=constantArc w := by
      unfold connectionTransport;rw [zero];apply (transport_solution_iff _ _ _).mpr
      change constantArc w=constantArc w+volterra ((pathLinearAction (I:=UnitTime) (E:=V) (F:=V)) 0 (constantArc w))
      have act := (pathLinearAction (I:=UnitTime) (E:=V) (F:=V)).map_zero
      rw [act,ContinuousLinearMap.zero_apply,volterra.map_zero,add_zero]
    change connectionTransport B sB.continuous z w (z-z) (1:UnitTime)=_
    rw [sub_self,id];rfl
  exact ⟨U,base,smooth_of_parallel_equation s law,law⟩

/-- A basis specified at one point extends simultaneously to a parallel
frame on a neighborhood. The frame and all of its derivative equations
are constructed before testing torsion or metric compatibility. -/
theorem local_flat_parallel_frame {A : V→ParallelCoefficient} {z : V}
    (s : ContDiffAt ℝ ∞ A z) (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y)
    (b : Fin 3→V) (basis : (Matrix.of (fun i j=>b j i) : Mat).det≠0) :
    ∃ E : Fin 3→V→V,(∀ i,E i z=b i) ∧ (∀ i,ContDiffAt ℝ ∞ (E i) z) ∧
      ∀ᶠ y in 𝓝 z,(movingFrameMatrix E y).det≠0 ∧ ∀ i,HasFDerivAt (E i) ((A y).flip (E i y)) y := by
  choose E init reg law using fun i=>local_flat_parallel_section s flat (b i)
  have live : (movingFrameMatrix E z).det≠0 := by simpa only [movingFrameMatrix,init] using basis
  exact ⟨E,init,reg,(frame_nonsingular_near (fun i=>(reg i).continuousAt) live).and (eventually_all.mpr law)⟩

end
end Ericksen.Variable
