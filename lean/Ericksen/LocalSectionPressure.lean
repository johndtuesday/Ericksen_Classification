import Ericksen.DevelopedPatch

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def SectionPlacement.restrict {U S : Set P} {s t} (m : SectionPlacement S s t) (sub : U⊆S) : SectionPlacement U s t :=
  ⟨m.map,fun x hx => m.section_map x (sub hx),fun x hx => m.regular x (sub hx),fun x hx => m.intertwines x (sub hx)⟩

/-- Separate pressure primitives are permitted on the neighborhoods of
different section labels. The directional reading is common. -/
def HasLocalSectionPressure {S s t} (m : SectionPlacement S s t) (k : ℝ) :=
  ∀ x∈S, ∃ U : Set P, IsOpen U ∧ x∈U ∧ ∃ sub : U⊆S, Nonempty (SectionPressure (m.restrict sub) k)

theorem local_section_conservation {S s t} (m : SectionPlacement S s t) {k : ℝ} (p : HasLocalSectionPressure m k)
    (ds : ∀ x∈S, ContDiffAt ℝ 2 s.position x) (dt : ∀ x∈S, ContDiffAt ℝ 2 t.position x)
    (us : ∀ x∈S, s.speed x≠0) (ut : ∀ x∈S, t.speed x≠0) (det : ∀ x∈S, discr (s.metric x)≠0)
    {x : P} (hx : x∈S) :
    fluxDiv (fun z => fluxSymbol (s.density z) (t.speed z) (s.metric z)) (fun z => t.connection z-s.connection z) x=s.density x*k := by
  obtain ⟨U,op,mem,sub,⟨q⟩⟩ := p x hx
  have nz (z) (hz : z∈U) : s.density z≠0 := by
    intro e; have sq := density_square s z (us z (sub hz))
    rw [e,zero_pow (by decide : 2≠0)] at sq
    exact mul_ne_zero (us z (sub hz)) (det z (sub hz)) sq.symm
  exact adapted_conservation op s t k (adapted_of_placement op (m.restrict sub) (fun z h => ds z (sub h))
    (fun z h => dt z (sub h)) nz q) (fun z h => us z (sub h)) (fun z h => ut z (sub h)) (fun z h => det z (sub h)) mem

theorem local_pressure_under_zoom {S s t} (op : IsOpen S) (m : SectionPlacement S s t) (f : V → V)
    (nz : s.scale≠0) (ct : ∀ x∈S, ContinuousAt s.position x)
    (matchG : undilate t.origin s.scale ∘ m.map=f ∘ undilate s.origin s.scale)
    (reg : ∀ x∈S, ContDiffAt ℝ 2 f (physicalPoint s x)) (k : ℝ)
    (press : ∀ x∈S, ∃ p, pressureBalances (pullMetric f) p (physicalPoint s x) ∧
      ∀ᶠ y in 𝓝 (physicalPoint s x), fderiv ℝ p y (s.generator.field y)=k) :
    HasLocalSectionPressure m (s.scale*k) := by
  intro x hx; obtain ⟨p,b,sl⟩ := press x hx
  have cen : ContinuousAt (physicalPoint s) x :=
    ((continuous_const.add (continuous_const.smul continuous_id) : Continuous (undilate s.origin s.scale)).continuousAt).comp (ct x hx)
  obtain ⟨U,sub,o,mem⟩ := _root_.mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) (cen.tendsto.eventually (b.and sl)))
  have inc : U⊆S := fun y hy => (sub hy).1
  let l := m.restrict inc
  have dev : PressureDevelopment l k := {
    map := f
    pressure := p
    matched := fun _ _ => Filter.EventuallyEq.of_eq matchG
    smooth := fun z hz => reg z (inc hz)
    regular := fun _ hz => (sub hz).2.1.1
    balance := fun _ hz => (sub hz).2.1.2
    along := fun _ hz => (sub hz).2.2 }
  exact ⟨U,o,mem,inc,⟨dev.sectionPressure nz⟩⟩

theorem DevelopedPatch.local_pressures {S s t d} (op : IsOpen S) (p : DevelopedPatch S s t d)
    (nz : s.scale≠0) (sc : t.scale=s.scale) (cs : ∀ x∈S, ContinuousAt s.position x)
    (ct : ∀ x∈S, ContinuousAt t.position x) :
    HasLocalSectionPressure (p.placement nz sc).forward (s.scale*forceSlope (placed p.chart) s.generator p.chart.base.coords) ∧
    HasLocalSectionPressure (p.placement nz sc).backward (t.scale*forceSlope (inverseCoord p.chart) t.generator (placed p.chart p.chart.base.coords)) := by
  constructor
  · exact local_pressure_under_zoom op _ (placed p.chart) nz cs (zoomMap_match _ _ _ nz)
      (fun x hx => (p.source_analytic _ (p.source_section x hx)).contDiffAt) _ (fun x hx => (p.pressures hx).1)
  · apply local_pressure_under_zoom op _ (inverseCoord p.chart) (sc ▸ nz) ct
    · change undilate s.origin t.scale ∘ zoomMap (inverseCoord p.chart) t.origin s.origin s.scale =_
      rw [sc]; exact zoomMap_match _ _ _ nz
    · exact fun x hx => (p.target_analytic _ (p.target_section x hx)).contDiffAt
    · exact fun x hx => (p.pressures hx).2

private lemma sep_ne {S} {f : ℕ → P → ℝ} (h : Separated S f) (n) {x} (hx : x∈S) : f n x≠0 := by
  obtain ⟨ε,pos,fl⟩ := h; exact abs_pos.mp (pos.trans_le (fl n x hx))

theorem phase_of_local_pressures (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular) (z : NormalZoom c q)
    (plus minus : ℝ) (p : ∀ n, HasLocalSectionPressure (z.placement n).forward ((q n).δ*plus))
    (r : ∀ n, HasLocalSectionPressure (z.placement n).backward ((q n).δ*minus)) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  let d := z.readings shape
  have op : IsOpen c.patch := isOpen_ball
  have ds (n x) (hx : x∈c.patch) : ContDiffAt ℝ 2 (z.source.sectionAt n).position x := (z.source_bounds.positions.regular n x hx).of_le (by decide)
  have dt (n x) (hx : x∈c.patch) : ContDiffAt ℝ 2 (z.target.sectionAt n).position x := (z.target_bounds.positions.regular n x hx).of_le (by decide)
  have iso (n x) (hx : x∈c.patch) := placement_density op (z.placement n) hx (ds n x hx) ((dt n x hx).differentiableAt (by norm_num))
  apply phase_of_orbit_sections c q shape d
  refine ⟨⟨z.source_bounds,z.target_bounds,z.phase,z.first,z.second,plus,minus⟩,?_,?_⟩
  · intro n x hx
    let A := fun y => fluxSymbol ((z.source.sectionAt n).density y) ((z.target.sectionAt n).speed y) ((z.source.sectionAt n).metric y)
    let b := fun y => (z.target.sectionAt n).connection y-(z.source.sectionAt n).connection y
    have eq := local_section_conservation _ (p n) (ds n) (dt n) (fun _ => sep_ne z.source_bounds.speed_floor n)
      (fun _ => sep_ne z.target_bounds.speed_floor n) (fun _ => sep_ne z.source_bounds.metric_floor n) hx
    have val (i) : fluxComponent (q n).a (q n).b i =ᶠ[𝓝 x] fluxComponent A b i := by
      filter_upwards [op.mem_nhds hx] with y hy; simp only [A,b,fluxComponent,z.first n y hy,z.phase n y hy]
    change fluxDiv A b x=_ at eq
    change fluxDiv (q n).a (q n).b x=(q n).δ*((z.source.sectionAt n).density x*plus)
    unfold fluxDiv partial₂ at eq ⊢; rw [(val 0).fderiv_eq,(val 1).fderiv_eq,eq]; ring
  · intro n x hx
    let A := fun y => fluxSymbol ((z.target.sectionAt n).density y) ((z.source.sectionAt n).speed y) ((z.target.sectionAt n).metric y)
    let b := fun y => (z.source.sectionAt n).connection y-(z.target.sectionAt n).connection y
    have eq := local_section_conservation _ (r n) (dt n) (ds n) (fun _ => sep_ne z.target_bounds.speed_floor n)
      (fun _ => sep_ne z.source_bounds.speed_floor n) (fun _ => sep_ne z.target_bounds.metric_floor n) hx
    have val (i) : fluxComponent (q n).c (q n).b i =ᶠ[𝓝 x] fun y => -fluxComponent A b i y := by
      filter_upwards [op.mem_nhds hx] with y hy
      simp only [A,b,fluxComponent,z.second n y hy,z.phase n y hy,iso n y hy,Pi.sub_apply]; ring
    change fluxDiv A b x=_ at eq
    change fluxDiv (q n).c (q n).b x=(q n).δ*(-((z.source.sectionAt n).density x*minus))
    unfold fluxDiv partial₂ at eq ⊢; rw [(val 0).fderiv_eq,(val 1).fderiv_eq,fderiv_neg,fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply]; rw [iso n x hx] at eq; linarith only [eq]

end
end Ericksen.Phase
