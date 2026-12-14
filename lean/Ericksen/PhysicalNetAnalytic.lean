import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Ericksen.NetCoordinatePolynomials
import Ericksen.DeterminedPolynomialAnalytic
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The actual twelve readings on the normalized principal chart satisfy a
determined polynomial system in ordinary coordinate displacements on a single
neighborhood. The positive gap ratio fixes the labeling of the nine-state. -/
theorem physical_net_coordinate_law {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3→V→ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let A:=Real.sqrt ρ
    let C:=Real.sqrt (ρ+1)
    ∀ᶠ y in 𝓝 F.base.coords,netPolynomialLaw (netCoordinateFields A C) (netCoordinateState L A C) y := by
  intro ρ A C
  have ha : A≠0 := (Real.sqrt_pos.mpr ord).ne'
  have hc : C≠0 := (Real.sqrt_pos.mpr (by dsimp [ρ]; linarith)).ne'
  filter_upwards [net.2.2.2,eventually_eventually_nhds.mpr net.2.2.2,physical_net_transport pos inj net ord] with y hy near tab
  intro k
  constructor
  · cases k with
    | inl j => exact ((hy.1 j).exp).differentiableAt (by decide)
    | inr k => exact (net_nine_smooth hy.1 A C k).differentiableAt (by decide)
  · intro h
    conv_lhs => rw [←basis_sum h,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _=>congrArg (h i * ·)
      (net_coordinate_partial ha hc hy.1 (near.mono fun _ hz=>hz.2.1) tab i k)

/-- Smooth physical data force joint real analyticity of the log lengths
and the entire nine-state at every nearby point of the actual normalized chart.
No hypothesis on the rank of the state or nonvanishing of a bend is needed. -/
theorem physical_net_chart_analytic {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3→V→ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let S:=netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
      (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    ∀ᶠ z in 𝓝 F.base.coords,(∀ i,AnalyticAt ℝ (L i) z) ∧ AnalyticAt ℝ S z := by
  intro ρ S
  filter_upwards [eventually_eventually_nhds.mpr (physical_net_coordinate_law pos inj net ord)] with z law
  have charts := analyticAt_pi_iff.mp (analytic_of_net_polynomial_law law)
  constructor
  · intro i
    have h : AnalyticAt ℝ (fun x=>Real.exp (L i x)) z := charts (Sum.inl i)
    have log := (analyticAt_log (Real.exp_pos (L i z))).comp (f:=fun x=>Real.exp (L i x)) h
    simpa [Function.comp_def] using log
  · exact analyticAt_pi_iff.mpr fun k=>charts (Sum.inr k)
end
end Ericksen.OneTwist
