import Ericksen.TangentSpeedFloor
import Ericksen.MeasuredDevelopment

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame
open scoped ContDiff

/-- Material and current based displacements of the limiting log-polar section. -/
def MarkedCylinder.sourceOffset {c : Chart} (m : MarkedCylinder c) (z : P) :=
  cylinderPlane m.g m.R (planar 1 0 z-planar 1 0 m.label)
def MarkedCylinder.targetOffset {c : Chart} (m : MarkedCylinder c) (z : P) :=
  cylinderPlane m.h (m.A*m.R) (planar m.M m.K z-planar m.M m.K m.label)

private theorem planar_smooth (M K : ℝ) : ContDiff ℝ ∞ (planar M K) := by
  let π (i : Fin 2) : P →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  have ang : ContDiff ℝ ∞ (fun x : P => M*x 1+K*x 0):=(contDiff_const.mul (π 1).contDiff).add (contDiff_const.mul (π 0).contDiff)
  apply contDiff_pi.mpr; intro i; fin_cases i
  · exact (π 0).contDiff.exp.mul ang.cos
  · exact (π 0).contDiff.exp.mul ang.sin

theorem MarkedCylinder.offsets_smooth {c : Chart} (m : MarkedCylinder c) :
    ContDiff ℝ ∞ m.sourceOffset ∧ ContDiff ℝ ∞ m.targetOffset :=
  ⟨(cylinderPlane m.g m.R).contDiff.comp ((planar_smooth 1 0).sub contDiff_const),
   (cylinderPlane m.h (m.A*m.R)).contDiff.comp ((planar_smooth m.M m.K).sub contDiff_const)⟩

theorem MarkedCylinder.offsets_at_label {c : Chart} (m : MarkedCylinder c) :
    m.sourceOffset m.label=0 ∧ m.targetOffset m.label=0 := by simp [MarkedCylinder.sourceOffset,MarkedCylinder.targetOffset]

/-- At the zero mark of the based tangent a single open label disk maps into
the common target box and its limiting inverse gives the material F5 slice. -/
theorem inverse_slice_disk {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : MarkedCylinder a.frame.chart) :
    ∃ r : ℝ,0<r ∧ ∀ z∈closedBall m.label r,m.targetOffset z∈box.domain ∧
      inverseProjection (rayEndpoint box.flow q.base (m.targetOffset z))=m.sourceOffset z := by
  let c:=a.frame.chart
  have mb : a.frame.chart.base.coords=0:=a.source_base.trans (by rw [q.at_zero]; exact q.normalized.2.2.2.2)
  have tb : placed a.frame.chart a.frame.chart.base.coords=0:=a.marked
  have origin : placed a.frame.chart 0=0:=by simpa only [mb] using tb
  have near : ∀ᶠ z in 𝓝 m.label,placed c (m.sourceOffset z)=m.targetOffset z := by
    simpa only [MarkedCylinder.sourceOffset,MarkedCylinder.targetOffset,origin,mb,zero_add] using m.log_slice
  have lim₁ : Tendsto m.sourceOffset (𝓝 m.label) (𝓝 0) := by simpa only [m.offsets_at_label.1] using m.offsets_smooth.1.continuous.continuousAt (x:=m.label) |>.tendsto
  have lim₂ : Tendsto m.targetOffset (𝓝 m.label) (𝓝 0) := by simpa only [m.offsets_at_label.2] using m.offsets_smooth.2.continuous.continuousAt (x:=m.label) |>.tendsto
  have src := lim₁.eventually (c.openSource.mem_nhds (mb ▸ c.hasBase : (0:V)∈c.source))
  have tgt := lim₂.eventually (isOpen_ball.mem_nhds (mem_ball_self box.flow.time_pos))
  have h := ((near.and src).and tgt).mono fun z hz => by
    have inv : inverseCoord c (m.targetOffset z)=m.sourceOffset z :=
      hz.1.1 ▸ congrArg Material.coords (c.leftInv _ hz.1.2)
    rw [show inverseCoord c=_ from a.inverse_map] at inv
    exact And.intro hz.2 inv
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp h
  exact ⟨r/2,half_pos pr,fun _ hz => sub (closedBall_subset_ball (half_lt_self pr) hz)⟩

/-- Finite target labels use the fixed F5 target disk. Finite material labels
use the normalized inverse from the analytic extension of that very frame. -/
def targetOrbitSlice {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (n : ℕ) : OrbitSection :=
  ⟨t,(g (q.index n)).point,(g (q.index n)).scale,m.targetOffset⟩

def sourceOrbitSlice {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (n : ℕ) : OrbitSection :=
  let f:=g (q.index n)
  ⟨s,inverseCoord f.chart f.point,f.scale,fun z => inverseProjection ((q.extension n).map (m.targetOffset z))⟩

/-- Every finite pair is based, and its restored material position agrees on
a germ with the actual inverse of the restored spatial position. -/
theorem finite_slice_germ {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (n : ℕ) (nz : brackets (g (q.index n)).state≠0) :
    let S:=sourceOrbitSlice q m n; let T:=targetOrbitSlice q m n
    S.position m.label=0 ∧ T.position m.label=0 ∧ ∀ᶠ z in 𝓝 m.label,
      S.origin+S.scale • S.position z=inverseCoord (g (q.index n)).chart (T.origin+T.scale • T.position z) := by
  let f:=g (q.index n)
  have zero:=m.offsets_at_label.2
  have lt : Tendsto m.targetOffset (𝓝 m.label) (𝓝 0) := by simpa only [zero] using m.offsets_smooth.2.continuous.continuousAt (x:=m.label) |>.tendsto
  have nonzero : f.scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr nz)
  refine ⟨?_,zero,?_⟩
  · change inverseProjection ((q.extension n).map (m.targetOffset m.label))=0
    rw [zero,(q.extension n).agrees.self_of_nhds]
    change f.scale⁻¹ • (inverseCoord f.chart (f.point+f.scale • 0)-inverseCoord f.chart f.point)=0
    simp
  · filter_upwards [lt.eventually (q.extension n).agrees] with z hz
    change inverseCoord f.chart f.point+f.scale • inverseProjection ((q.extension n).map (m.targetOffset z))=_
    rw [hz]
    change inverseCoord f.chart f.point+f.scale • (f.scale⁻¹ • (_-inverseCoord f.chart f.point))=_
    rw [smul_smul,mul_inv_cancel₀ nonzero,one_smul]; abel

/-- Uniform convergence on one fixed closed label disk of both finite based
positions to their explicit log-polar developments. -/
theorem finite_slice_limits {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : MarkedCylinder a.frame.chart) :
    ∃ r : ℝ,0<r ∧ (∀ z∈closedBall m.label r,m.targetOffset z∈box.domain) ∧
      TendstoUniformlyOn (fun n => (sourceOrbitSlice q m n).position) m.sourceOffset atTop (closedBall m.label r) ∧
      TendstoUniformlyOn (fun n => (targetOrbitSlice q m n).position) m.targetOffset atTop (closedBall m.label r) := by
  obtain ⟨r,pr,eq⟩:=inverse_slice_disk q a m
  refine ⟨r,pr,fun z hz => (eq z hz).1,?_,?_⟩
  · have h:=q.all_jets []
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε pe
    filter_upwards [h ε pe] with n hn z hz
    have p:=hn (m.targetOffset z) (eq z hz).1
    change dist (m.sourceOffset z) (inverseProjection ((q.extension n).map (m.targetOffset z)))<ε
    rw [←(eq z hz).2]
    exact lt_of_le_of_lt (show dist (inverseProjection _) (inverseProjection _)≤_ from
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) p
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε pos; exact Eventually.of_forall fun n z hz => by simpa [targetOrbitSlice] using pos

end
end Ericksen.Plane
