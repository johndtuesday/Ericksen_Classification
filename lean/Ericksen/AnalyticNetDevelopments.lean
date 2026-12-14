import Ericksen.NetDevelopmentPolynomials
import Ericksen.PolynomialFrameTransport
import Ericksen.AnalyticCoordinatePrimitive
import Ericksen.PhysicalChartDomain
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Any actual smooth Euclidean development with the given constant-weight
principal metric is analytic on a determined net. Its measured frame
components solve the polynomial Koszul transport equations. -/
theorem analytic_net_development {L : Fin 3→V→ℝ} {A C : ℝ} {w z : V} {F : V→V}
    (ha : A≠0) (hc : C≠0) (nw : ∀ i,w i≠0)
    (law : ∀ᶠ y in 𝓝 z,netPolynomialLaw (netCoordinateFields A C) (netCoordinateState L A C) y)
    (data : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y ∧ (∀ i,ContDiffAt ℝ ∞ (L i) y) ∧
      ∀ S T,Ericksen.Tilt.derivativeMetric F y S T=netMetric L w y S T) : AnalyticAt ℝ F z := by
  apply analyticAt_pi_iff.mpr
  intro a
  let g := fun y=>F y a
  let T (y : V) (j : Fin 3) := netD L j g y
  have cn := net_developed_connection nw data
  have frame := analytic_polynomial_frame_transport law (netDevelopmentRates A C w) T (by
    filter_upwards [cn,data] with y rows sm
    intro j
    have dt : ContDiffAt ℝ ∞ (fun x=>T x j) y := by
      simp only [T,netD_eq]
      exact ((sm.2.1 j).neg.exp).mul (pd_smooth (contDiffAt_pi.mp sm.1 a) j)
    refine ⟨dt.differentiableAt (by decide),?_⟩
    intro h
    conv_lhs => rw [←basis_sum h,map_sum]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (h i * ·)
    change pd i (fun x=>T x j) y=_
    rw [net_pd_from_frame]
    rw [show netD L i (fun x=>T x j) y=∑ k,gamma w (netBracketSlots (netBends L y)) i j k*T y k from rows i j a]
    simp only [Finset.mul_sum,net_development_rate_eval L ha hc,mul_assoc])
  have lens j : AnalyticAt ℝ (netLapse L j) z := analyticAt_pi_iff.mp (analytic_of_net_polynomial_law law) (Sum.inl j)
  apply analytic_coordinate_primitive (a:=fun j x=>netLapse L j x*T x j) (fun j=>(lens j).mul (analyticAt_pi_iff.mp frame j))
  filter_upwards [data] with y hy
  refine ⟨(contDiffAt_pi.mp hy.1 a).differentiableAt (by decide),?_⟩
  intro h
  conv_lhs => rw [←basis_sum h,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _=>congrArg (h i * ·) (net_pd_from_frame L i g y)

/-- Both original Cartesian developments and their actual inverse pressure
coordinates are analytic at all corresponding nearby marks, including
points where the rank of the nine-state drops. -/
theorem physical_net_developments_analytic {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3→V→ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    ∀ᶠ y in 𝓝 F.base.coords,AnalyticAt ℝ (placed F) y ∧ AnalyticAt ℝ (placed J) y ∧
      AnalyticAt ℝ (inverseCoord F) (placed F y) ∧ AnalyticAt ℝ (inverseCoord J) (placed J y) := by
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  have ha : Real.sqrt ρ≠0 := (Real.sqrt_pos.mpr ord).ne'
  have hc : Real.sqrt (ρ+1)≠0 := (Real.sqrt_pos.mpr (show 0<ρ+1 by dsimp [ρ]; linarith)).ne'
  have sj := J.openSource.mem_nhds J.hasBase
  rw [net.2.1] at sj
  have sr : ∀ᶠ y in 𝓝 F.base.coords,y∈F.source ∧ y∈J.source := inter_mem (F.openSource.mem_nhds F.hasBase) sj
  filter_upwards [eventually_eventually_nhds.mpr (physical_net_coordinate_law pos inj net ord),
    eventually_eventually_nhds.mpr (sr.and net.2.2.2)] with y law reg
  have af := analytic_net_development ha hc (fun _=>one_ne_zero) law (reg.mono fun x h=>
    ⟨F.smooth.contDiffAt (F.openSource.mem_nhds h.1.1),h.2.1,fun S T=>(h.2.2.2.2 S T).1⟩)
  have aj := analytic_net_development ha hc (fun k=>inv_ne_zero (pos k).ne') law (reg.mono fun x h=>
    ⟨J.smooth.contDiffAt (J.openSource.mem_nhds h.1.2),h.2.1,fun S T=>(h.2.2.2.2 S T).2⟩)
  have inverse (K : Chart) (mem : y∈K.source) (a : AnalyticAt ℝ (placed K) y) :
      AnalyticAt ℝ (inverseCoord K) (placed K y) :=
    chart_image_analytic K (singleton_subset_iff.mpr mem) (fun x h=>(mem_singleton_iff.mp h) ▸ a)
      _ ⟨y,mem_singleton _,rfl⟩
  exact ⟨af,aj,inverse F reg.self_of_nhds.1.1 af,inverse J reg.self_of_nhds.1.2 aj⟩
end
end Ericksen.OneTwist
