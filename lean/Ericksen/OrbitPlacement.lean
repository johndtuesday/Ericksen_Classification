import Ericksen.OrbitFluxTransport

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame KillingFlow
open scoped ContDiff
noncomputable section

def placed (c : Chart) (y : V) := (c.place ⟨y⟩).coords

/-- One actual oriented zoom chart with both Euclidean sections, a measured
unit determinant and forward differential intertwining in physical space. -/
structure OrbitPlacement (S : Set P) (s t : OrbitSection) where
  chart : Chart
  inside : ∀ x∈S, s.position x∈chart.source
  on_section : ∀ x∈S, placed chart (s.position x)=t.position x
  volume : ∀ x∈S, (gradient chart.place (s.position x)).det=1
  push : ∀ x∈S, ∀ᶠ y in 𝓝 (s.position x),
    fderiv ℝ (placed chart) y (s.zoomGenerator.field y)=t.zoomGenerator.field (placed chart y)

private theorem placed_reg (c : Chart) {x : V} (hx : x∈c.source) : ContDiffAt ℝ 2 (placed c) x :=
  (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)

private theorem inverse_reg (c : Chart) {y : V} (hy : y∈c.target) : ContDiffAt ℝ 2 (inverseCoord c) y :=
  (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)

def OrbitPlacement.forward {S s t} (m : OrbitPlacement S s t) : SectionPlacement S s t where
  map := placed m.chart
  section_map := m.on_section
  regular x hx := placed_reg _ (m.inside x hx)
  intertwines x hx := (m.push x hx).and (m.chart.openSource.mem_nhds (m.inside x hx)) |>.mono
    fun _ h => ⟨(placed_reg _ h.2).differentiableAt (by norm_num),h.1⟩

/-- The actual chart inverse intertwines the two generators in the reverse
direction. The same source neighborhood supplies both stress comparisons. -/
def OrbitPlacement.backward {S s t} (m : OrbitPlacement S s t) : SectionPlacement S t s := by
  let c := m.chart
  have inside (x) (hx : x∈S) : t.position x∈c.target := m.on_section x hx ▸ c.mapsTo _ (m.inside x hx)
  have left (x) (hx : x∈c.source) : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  have right (y) (hy : y∈c.target) : placed c (inverseCoord c y)=y := congrArg Current.coords (c.rightInv _ hy)
  have sect (x) (hx : x∈S) : inverseCoord c (t.position x)=s.position x := m.on_section x hx ▸ left _ (m.inside x hx)
  refine ⟨inverseCoord c,sect,fun x hx => inverse_reg _ (inside x hx),?_⟩
  intro x hx
  have base := (inverse_reg c (inside x hx)).continuousAt
  have pull : Tendsto (inverseCoord c) (𝓝 (t.position x)) (𝓝 (s.position x)) := by simpa only [sect x hx] using base.tendsto
  filter_upwards [pull.eventually (m.push x hx),c.openTarget.mem_nhds (inside x hx)] with y law hy
  have X := c.inverseMapsTo y hy
  have inv := (inverse_reg c hy).differentiableAt (by norm_num)
  have df := (placed_reg c X).differentiableAt (by norm_num)
  have eq : inverseCoord c ∘ placed c =ᶠ[𝓝 (inverseCoord c y)] id := Filter.mem_of_superset (c.openSource.mem_nhds X) left
  have deriv := eq.fderiv_eq (𝕜 := ℝ)
  have inv' : DifferentiableAt ℝ (inverseCoord c) (placed c (inverseCoord c y)) := (right y hy).symm ▸ inv
  rw [fderiv_comp (inverseCoord c y) inv' df,fderiv_id] at deriv
  change fderiv ℝ (placed c) (inverseCoord c y) _=t.zoomGenerator.field (placed c (inverseCoord c y)) at law
  rw [right y hy] at deriv law
  refine ⟨inv,?_⟩
  rw [← law]; exact DFunLike.congr_fun deriv _

/-- Signed density matching follows from the actual unit-Jacobian placement
and the differentiated section/flow identity. -/
theorem placement_density {S s t} (op : IsOpen S) (m : OrbitPlacement S s t) {x : P} (hx : x∈S)
    (ds : ContDiffAt ℝ 2 s.position x) (dt : DifferentiableAt ℝ t.position x) : t.density x=s.density x := by
  have eq := congrArg Matrix.det (placement_axes op m.forward hx ds dt)
  have jac : chartJac m.forward.map (s.position x)=gradient m.chart.place (s.position x) := chartJac_eq ((m.forward.regular _ hx).differentiableAt (by norm_num))
  simpa only [det_mul,jac,m.volume x hx,one_mul,axes_det] using eq.symm

/-- At the section the three stress tests use the actual right
Cauchy–Green tensor of the corresponding placement. -/
theorem placement_metric_test {S s t} (op : IsOpen S) (m : SectionPlacement S s t) {x : P} (hx : x∈S)
    (ds : ContDiffAt ℝ 2 s.position x) (dt : DifferentiableAt ℝ t.position x) :
    (s.axes x).transpose.mulVec ((pullMetric m.map (s.position x)).mulVec (s.velocity x))=
      (t.axes x).transpose.mulVec (t.velocity x) := by
  have base := placement_axes op m hx ds dt
  have col : (chartJac m.map (s.position x)).mulVec (s.velocity x)=t.velocity x := funext fun i => congrFun (congrFun base i) 2
  change (s.axes x).transpose.mulVec (((chartJac m.map _).transpose*chartJac m.map _).mulVec _)=_
  rw [← mulVec_mulVec,col,mulVec_mulVec,← transpose_mul,base]

/-- Ordinary pressure balance for the metric stress and its constant
directional slope, evaluated on the selected section. -/
structure SectionPressure {S s t} (m : SectionPlacement S s t) (slope : ℝ) where
  pressure : V → ℝ
  regular : ∀ x∈S, DifferentiableAt ℝ pressure (s.position x)
  balance : ∀ x∈S, ∀ i, divergence (pullMetric m.map) (s.position x) i=partialD i pressure (s.position x)
  along : ∀ x∈S, fderiv ℝ pressure (s.position x) (s.velocity x)=slope

def adapted_of_placement {S s t} (op : IsOpen S) (m : SectionPlacement S s t)
    (ds : ∀ x∈S, ContDiffAt ℝ 2 s.position x) (dt : ∀ x∈S, ContDiffAt ℝ 2 t.position x)
    (nz : ∀ x∈S, s.density x≠0) {k : ℝ} (p : SectionPressure m k) : AdaptedStress S s t k where
  chart := s.flowChart
  stress := pullMetric m.map
  pressure := p.pressure
  on_slice x _ := flow_slice s x
  basis x hx := flow_chart_basis _ _ ((ds x hx).differentiableAt (by norm_num))
  chart_reg x hx := flow_chart_regular _ _ _ (by rw [labels_slice]; exact ds x hx)
  stress_reg x hx := pullMetric_diff _ (m.regular x hx)
  symmetric _ _ := Eventually.of_forall (pullMetric_symmetric _)
  metric_test x hx := placement_metric_test op m hx (ds x hx) ((dt x hx).differentiableAt (by norm_num))
  pressure_reg := p.regular
  equilibrium := p.balance
  pressure_slope := p.along
  stationary x hx := flux_stationary s _ (Filter.mem_of_superset (op.mem_nhds hx) ds)
    (pullMetric_diff _ (m.regular x hx)) (placement_stress_transport op m ds dt nz hx)

private theorem section_density_ne {c q speed a b} {r : BasedRuler c q speed a b} (h : r.SectionBounds)
    (n x) (hx : x∈c.patch) : (r.sectionAt n).density x≠0 := by
  have nz {f : ℕ → P → ℝ} (sep : Separated c.patch f) : f n x≠0 := by
    obtain ⟨ε,p,b⟩ := sep; exact abs_pos.mp (p.trans_le (b n x hx))
  intro zero
  have eq := density_square (r.sectionAt n) x (nz h.speed_floor)
  rw [zero,zero_pow (by decide : 2≠0)] at eq
  exact (mul_ne_zero (nz h.speed_floor) (nz h.metric_floor)) eq.symm

theorem phase_of_matched_placements (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular)
    (d : DevelopedReadings c q) (g : SectionGeometry d)
    (m : ∀ n, OrbitPlacement c.patch (d.source.sectionAt n) (d.target.sectionAt n))
    (p : ∀ n, SectionPressure (m n).forward ((q n).δ*g.plus))
    (r : ∀ n, SectionPressure (m n).backward ((q n).δ*g.minus)) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  have ds (n x) (hx : x∈c.patch) : ContDiffAt ℝ 2 (d.source.sectionAt n).position x := (g.source.positions.regular n x hx).of_le (by decide)
  have dt (n x) (hx : x∈c.patch) : ContDiffAt ℝ 2 (d.target.sectionAt n).position x := (g.target.positions.regular n x hx).of_le (by decide)
  exact phase_of_cartesian_equilibrium c q shape d g (fun n x hx => placement_density Metric.isOpen_ball (m n) hx
    (ds n x hx) ((dt n x hx).differentiableAt (by norm_num)))
    (fun n => adapted_of_placement Metric.isOpen_ball _ (ds n) (dt n) (section_density_ne g.source n) (p n))
    (fun n => adapted_of_placement Metric.isOpen_ball _ (dt n) (ds n) (section_density_ne g.target n) (r n))

end
end Ericksen.Phase
