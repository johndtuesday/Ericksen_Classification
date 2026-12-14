import Ericksen.TangentPressures
import Ericksen.IsochoricInverseChart
import Ericksen.TangentEigenframe
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local Phase Cartesian Matrix
open scoped ContDiff

theorem inverse_affine_of_forward (c : Chart) {x : V} (hx : x∈c.source) {L : V →L[ℝ] V} {k : V}
    (aff : placed c =ᶠ[𝓝 x] fun z => L z+k) :
    ∃ J : V →L[ℝ] V, ∃ b : V, inverseCoord c =ᶠ[𝓝 (placed c x)] fun z => J z+b := by
  let f := placed c; let F := inverseCoord c; let y := f x
  have iy : F y=x := congrArg Material.coords (c.leftInv _ hx)
  have hy := c.mapsTo _ hx
  have df := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have dinv : DifferentiableAt ℝ F y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have eq : F ∘ f =ᶠ[𝓝 x] id := Filter.mem_of_superset (c.openSource.mem_nhds hx) fun w hw => congrArg Material.coords (c.leftInv _ hw)
  have fl : fderiv ℝ f x=L := aff.fderiv_eq.trans (L.hasFDerivAt.add_const k).fderiv
  let J := fderiv ℝ F y
  have der := fderiv_comp (f := f) (g := F) x dinv df
  rw [eq.fderiv_eq,fl,fderiv_id] at der
  have left (w) : J (L w)=w := DFunLike.congr_fun der.symm w
  have back : Tendsto F (𝓝 y) (𝓝 x) := iy ▸ dinv.continuousAt.tendsto
  refine ⟨J,-J k,?_⟩
  filter_upwards [back.eventually aff,c.openTarget.mem_nhds hy] with z af hz
  have right : placed c (F z)=z := congrArg Current.coords (c.rightInv _ hz)
  have ai := congrArg J (right.symm.trans af); rw [map_add,left] at ai
  change F z=J z+ -J k
  rw [ai]; abel

structure TranslationChartAt (d : Vec 3) (T : V → RulerData) (U : Set V) (u v y : V) where
  frame : BasedFrame d
  marked : (frame.chart.place frame.chart.base).coords=y
  source_base : frame.chart.base.coords=inverseProjection (T y)
  target_subset : frame.chart.target⊆U
  inverse_map : inverseCoord frame.chart=inverseProjection ∘ T
  axes : frame.axes=fun z => stateAxes d (T z)
  analytic_forward : AnalyticOnNhd ℝ (placed frame.chart) frame.chart.source
  determinant_one : ∀ x∈frame.chart.source,(gradient frame.chart.place x).det=1
  strain : ∀ z∈frame.chart.target,spatialB frame.chart z=stateStrain d (T z)
  inverse_translation : ∀ z∈frame.chart.target,fderiv ℝ (inverseCoord frame.chart) z v=u
  forward_translation : ∀ x∈frame.chart.source,fderiv ℝ (placed frame.chart) x u=v
  nonaffine_forward : ∀ x∈frame.chart.source,∀ L : V →L[ℝ] V,∀ b : V,¬ placed frame.chart =ᶠ[𝓝 x] fun z => L z+b

private theorem balance_congr {A B : V → Mat} {p : V → ℝ} {y : V} (eq : A =ᶠ[𝓝 y] B)
    (hp : pressureBalances B p y) : pressureBalances A p y := by
  filter_upwards [hp,eventually_eventually_nhds.mpr eq] with x h e; refine ⟨h.1,?_⟩
  intro i; rw [← h.2 i]; apply Finset.sum_congr rfl; intro j _
  have ee : (fun z => A z i j) =ᶠ[𝓝 x] (fun z => B z i j) := e.mono fun z hz => congrArg (fun M : Mat => M i j) hz
  exact DFunLike.congr_fun ee.fderiv_eq _

theorem AnalyticTranslationTangent.physical_chart {d box g s t}
    (q : AnalyticTranslationTangent (d := d) box g s t) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (nz : ∀ n,brackets (g n).state≠0) {y : V} (hy : y∈box.domain) :
    Nonempty (TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y) := by
  let T := rayEndpoint box.flow q.base
  let F := inverseProjection ∘ T
  have props := q.volume_strain pos inj nz
  have reg : AnalyticOnNhd ℝ F box.domain := fun z hz => (inverseProjection.analyticAt _).comp (q.analytic z hz)
  obtain ⟨c,mark,src,sub,inv,vol,jacob,forward⟩ :=
    chart_of_analytic_inverse isOpen_ball F reg (fun z hz => (props z hz).1) hy
  let o := (c.place c.base).coords
  have mem : o∈c.target := c.mapsTo _ c.hasBase
  have str (z) (hz : z∈c.target) : spatialB c z=stateStrain d (T z) := by
    change gradient c.place (inverseCoord c z) * (gradient c.place (inverseCoord c z)).transpose=_
    rw [inv,jacob z hz]; change (jac F z).adjugate * _ = _
    rw [← measured_inverse_matrix (q.law z (sub hz))]; rfl
  have st : spatialB c =ᶠ[𝓝 o] stateStrain d ∘ T := Filter.mem_of_superset (c.openTarget.mem_nhds mem) str
  obtain ⟨p,r,hp,hr⟩ := q.pressure_germs pos inj nz o (sub mem)
  have iso : isochoric c := ⟨c.source,c.openSource,c.hasBase,Subset.rfl,vol⟩
  have pair : ∀ᶠ z in 𝓝 o, tracePair (spatialB c z)=tracePair (diagonal d) := by
    filter_upwards [c.openTarget.mem_nhds mem] with z hz; rw [str z hz]; exact (props _ (sub hz)).2
  have inc := incompressible_of_fixed_pair_pressures c iso pair (balance_congr st hp)
    (balance_congr (st.mono (fun _ e => congrArg Matrix.adjugate e)) hr)
  let U := fun z => stateAxes d (T z)
  have frame : ∀ᶠ z in 𝓝 o, (U z).det=1 ∧ (U z).transpose*U z=1 ∧ spatialB c z=BlockStress.conjugate (U z) (diagonal d) ∧
      ∀ i j,ContDiffAt ℝ ∞ (fun w => U w i j) z := by
    filter_upwards [c.openTarget.mem_nhds mem] with z hz
    obtain ⟨a,b,e⟩ := q.spectrum pos inj nz z (sub hz)
    exact ⟨a,b,(str _ hz).trans e,fun i j => ((state_axes_analytic d i j _ trivial).comp (q.analytic _ (sub hz))).contDiffAt⟩
  let a : BasedFrame d := ⟨c,inc,U,frame⟩
  have push (z) (hz : z∈c.target) : fderiv ℝ (inverseCoord c) z q.v=q.u := by rw [inv]; exact q.translation z (sub hz)
  refine ⟨⟨a,mark,src,sub,inv,rfl,forward,vol,str,push,?_,?_⟩⟩
  · intro x hx; let z := placed c x; have hz := c.mapsTo _ hx
    have back : inverseCoord c z=x := congrArg Material.coords (c.leftInv _ hx)
    have eq : placed c ∘ inverseCoord c =ᶠ[𝓝 z] id := Filter.mem_of_superset (c.openTarget.mem_nhds hz)
      fun w hw => congrArg Current.coords (c.rightInv w hw)
    have di := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).differentiableAt (by simp)
    have df := (forward x hx).differentiableAt
    have h := fderiv_comp (f := inverseCoord c) (g := placed c) z (back.symm ▸ df) di
    rw [eq.fderiv_eq,fderiv_id,back] at h
    change fderiv ℝ (placed c) x q.u=q.v
    rw [← push z hz]; exact DFunLike.congr_fun h.symm q.v
  · intro x hx L b aff
    obtain ⟨J,k,iv⟩ := inverse_affine_of_forward c hx aff
    rw [inv] at iv
    exact q.nonaffine _ (sub (c.mapsTo _ hx)) J k iv
end
end Ericksen.Frame
