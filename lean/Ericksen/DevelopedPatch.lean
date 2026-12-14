import Ericksen.PhysicalChartDomain

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def physicalPoint (s : OrbitSection) (x : P) := undilate s.origin s.scale (s.position x)

/-- One connected open material domain of an actual based chart contains
the physical source section. Its image supplies the spatial domain. Spectral and Killing equations are
specified only on germs of the two original marked points. -/
structure DevelopedPatch (S : Set P) (s t : OrbitSection) (d : ℝ) where
  chart : Chart
  equilibrium : incompressible chart
  source : Set V
  source_open : IsOpen source
  source_conn : IsPreconnected source
  source_sub : source ⊆ chart.source
  source_base : chart.base.coords∈source
  source_analytic : AnalyticOnNhd ℝ (placed chart) source
  source_section : ∀ x∈S, physicalPoint s x∈source
  on_section : ∀ x∈S, placed chart (physicalPoint s x)=physicalPoint t x
  push : ∀ᶠ y in 𝓝 chart.base.coords, fderiv ℝ (placed chart) y (s.generator.field y)=t.generator.field (placed chart y)
  spectral : ∀ᶠ y in 𝓝 (placed chart chart.base.coords), (spatialB chart y-d • (1:Mat)).det=0

def DevelopedPatch.target {S s t d} (p : DevelopedPatch S s t d) : Set V := placed p.chart '' p.source

theorem DevelopedPatch.target_open {S s t d} (p : DevelopedPatch S s t d) : IsOpen p.target :=
  chart_image_open _ p.source_open p.source_sub

theorem DevelopedPatch.target_conn {S s t d} (p : DevelopedPatch S s t d) : IsPreconnected p.target :=
  p.source_conn.image _ (p.chart.smooth.continuousOn.mono p.source_sub)

theorem DevelopedPatch.target_sub {S s t d} (p : DevelopedPatch S s t d) : p.target⊆p.chart.target := by
  rintro _ ⟨x,hx,rfl⟩; exact p.chart.mapsTo _ (p.source_sub hx)

theorem DevelopedPatch.target_base {S s t d} (p : DevelopedPatch S s t d) : placed p.chart p.chart.base.coords∈p.target :=
  ⟨_,p.source_base,rfl⟩

theorem DevelopedPatch.target_analytic {S s t d} (p : DevelopedPatch S s t d) : AnalyticOnNhd ℝ (inverseCoord p.chart) p.target :=
  chart_image_analytic _ p.source_sub p.source_analytic

theorem DevelopedPatch.target_section {S s t d} (p : DevelopedPatch S s t d) (x) (hx : x∈S) : physicalPoint t x∈p.target :=
  ⟨_,p.source_section x hx,p.on_section x hx⟩

private lemma gen_analytic (g : Generator 0) (x : V) : AnalyticAt ℝ g.field x := by
  have eq : g.field=fun z => g.rotation z+g.translation := by funext z; simp [Generator.field]
  rw [eq]; exact (g.rotation.analyticAt x).add analyticAt_const

private lemma analytic_entry {f : V → V} {x : V} (a : AnalyticAt ℝ f x) (i j : Fin 3) :
    AnalyticAt ℝ (fun z => Cartesian.jac f z i j) x := by
  have e : AnalyticAt ℝ (fun z => fderiv ℝ f z (basisVector j)) x :=
    ((ContinuousLinearMap.apply ℝ V (basisVector j : V)).analyticAt _).comp a.fderiv
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _:Fin 3 => ℝ) i).analyticAt _).comp e

private lemma analytic_det {F : V → Mat} {x : V} (a : ∀ i j, AnalyticAt ℝ (fun z => F z i j) x) :
    AnalyticAt ℝ (fun z => (F z).det) x := by
  simp only [det_fin_three]
  all_goals repeat
    first | apply AnalyticAt.add | apply AnalyticAt.sub | apply AnalyticAt.neg | apply AnalyticAt.mul | exact a _ _

theorem DevelopedPatch.volume {S s t d} (p : DevelopedPatch S s t d) :
    EqOn (fun z => (gradient p.chart.place z).det) (fun _ => 1) p.source := by
  obtain ⟨N,op,b,_,vol⟩ := p.equilibrium.1
  have an : AnalyticOnNhd ℝ (fun z => (gradient p.chart.place z).det) p.source :=
    fun y hy => analytic_det (fun i j => analytic_entry (p.source_analytic y hy) i j)
  exact an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const p.source_conn p.source_base
    (Filter.mem_of_superset (op.mem_nhds b) vol)

theorem DevelopedPatch.push_on {S s t d} (p : DevelopedPatch S s t d) :
    ∀ x∈p.source, fderiv ℝ (placed p.chart) x (s.generator.field x)=t.generator.field (placed p.chart x) := by
  have a : AnalyticOnNhd ℝ (fun z => fderiv ℝ (placed p.chart) z (s.generator.field z)) p.source := by
    intro x hx
    let comp := (ContinuousLinearMap.apply ℝ V : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V)
    exact (comp.analyticAt_bilinear _).comp ((gen_analytic s.generator x).prod (p.source_analytic x hx).fderiv)
  have b : AnalyticOnNhd ℝ (fun z => t.generator.field (placed p.chart z)) p.source :=
    fun y hy => (gen_analytic _ _).comp (p.source_analytic y hy)
  exact fun _ hx => a.eqOn_of_preconnected_of_eventuallyEq b p.source_conn p.source_base p.push hx

/-- Inverse differential intertwining follows from the physical forward
germ and the two-sided smooth chart. -/
theorem inverse_push_germ (c : Chart) (g h : Generator 0)
    (law : ∀ᶠ y in 𝓝 c.base.coords, fderiv ℝ (placed c) y (g.field y)=h.field (placed c y)) :
    ∀ᶠ z in 𝓝 (placed c c.base.coords), fderiv ℝ (inverseCoord c) z (h.field z)=g.field (inverseCoord c z) := by
  let f := placed c
  let ψ := inverseCoord c
  have hy := c.mapsTo _ c.hasBase
  have dl (x) (hx : x∈c.source) : DifferentiableAt ℝ f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have dr (y) (hy : y∈c.target) : DifferentiableAt ℝ ψ y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have left (x) (hx : x∈c.source) : ψ (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have right (y) (hy : y∈c.target) : f (ψ y)=y := congrArg Current.coords (c.rightInv _ hy)
  have pull : Tendsto ψ (𝓝 (f c.base.coords)) (𝓝 c.base.coords) := by
    have ct := (dr (f c.base.coords) hy).continuousAt.tendsto
    rwa [left _ c.hasBase] at ct
  filter_upwards [pull.eventually law,c.openTarget.mem_nhds hy] with y he ymem
  have src := c.inverseMapsTo _ ymem
  have eq : ψ ∘ f =ᶠ[𝓝 (ψ y)] id := Filter.mem_of_superset (c.openSource.mem_nhds src) left
  have d := eq.fderiv_eq (𝕜 := ℝ)
  have reg : DifferentiableAt ℝ ψ (f (ψ y)) := (right y ymem).symm ▸ dr _ ymem
  rw [fderiv_comp _ reg (dl _ src),fderiv_id,right y ymem] at d
  change fderiv ℝ f (ψ y) _=h.field (f (ψ y)) at he
  rw [right y ymem] at he; rw [← he]; exact DFunLike.congr_fun d _

/-- Transferring the marked spatial spectral germ to a realized section
uses the analytic forward Gram pencil on the connected material domain. -/
theorem DevelopedPatch.spectrum_of_germ {S s t axial} (p : DevelopedPatch S s t axial) (d : ℝ)
    (spectral : ∀ᶠ y in 𝓝 (placed p.chart p.chart.base.coords), (spatialB p.chart y-d • (1:Mat)).det=0) {x : P} (hx : x∈S) :
    (spatialB p.chart (physicalPoint t x)-d • (1:Mat)).det=0 := by
  let f := placed p.chart
  let B := fun y => gradient p.chart.place y*(gradient p.chart.place y).transpose
  have eq (y) (hy : y∈p.source) : spatialB p.chart (f y)=B y := by
    have inv := congrArg Material.coords (p.chart.leftInv y (p.source_sub hy))
    simp only [spatialB,B,f,placed,inv]
  have an : AnalyticOnNhd ℝ (fun y => (B y-d • (1:Mat)).det) p.source := by
    intro y hy; apply analytic_det; intro i j
    have a (i j) := analytic_entry (p.source_analytic y hy) i j
    exact (Finset.univ.analyticAt_sum (fun k _ => (a i k).mul (a j k))).sub analyticAt_const
  have sp := (p.source_analytic _ p.source_base).continuousAt.tendsto.eventually spectral
  have germ : (fun y => (B y-d • (1:Mat)).det) =ᶠ[𝓝 p.chart.base.coords] fun _ => 0 := by
    filter_upwards [p.source_open.mem_nhds p.source_base,sp] with y hy he
    rw [← eq y hy]; exact he
  have e := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const p.source_conn p.source_base germ (p.source_section x hx)
  rw [← p.on_section x hx,eq _ (p.source_section x hx)]; exact e

theorem DevelopedPatch.section_spectrum {S s t d} (p : DevelopedPatch S s t d) {x : P} (hx : x∈S) :
    (spatialB p.chart (physicalPoint t x)-d • (1:Mat)).det=0 := p.spectrum_of_germ d p.spectral hx

def DevelopedPatch.placement {S s t d} (p : DevelopedPatch S s t d) (nz : s.scale≠0) (sc : t.scale=s.scale) :
    OrbitPlacement S s t :=
  physicalPlacement _ _ _ nz sc (fun x hx => p.source_sub (p.source_section x hx))
    (fun x hx => by simpa only [physicalPoint,sc] using p.on_section x hx)
    (fun x hx => p.volume (p.source_section x hx))
    (fun x hx => Filter.mem_of_superset (p.source_open.mem_nhds (p.source_section x hx)) p.push_on)

/-- Both pressures are supplied locally at every physical section point.
Either longitudinal reading is fixed by its value at the original chart base. -/
theorem DevelopedPatch.pressures {S s t d} (p : DevelopedPatch S s t d) {x : P} (hx : x∈S) :
    (∃ q, pressureBalances (pullMetric (placed p.chart)) q (physicalPoint s x) ∧
      ∀ᶠ y in 𝓝 (physicalPoint s x), fderiv ℝ q y (s.generator.field y)=forceSlope (placed p.chart) s.generator p.chart.base.coords) ∧
    (∃ q, pressureBalances (pullMetric (inverseCoord p.chart)) q (physicalPoint t x) ∧
      ∀ᶠ y in 𝓝 (physicalPoint t x), fderiv ℝ q y (t.generator.field y)=forceSlope (inverseCoord p.chart) t.generator
        (placed p.chart p.chart.base.coords)) := by
  obtain ⟨a,b,ha,hb⟩ := metric_pressures_of_incompressible p.chart p.equilibrium
  exact ⟨(pressure_on_analytic_domain p.source_open p.source_conn _ _ _ p.source_analytic p.source_base p.push ha).2 _ (p.source_section x hx),
    (pressure_on_analytic_domain p.target_open p.target_conn _ _ _ p.target_analytic p.target_base
      (inverse_push_germ _ _ _ p.push) hb).2 _ (p.target_section x hx)⟩

end
end Ericksen.Phase
