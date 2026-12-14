import Ericksen.UnitSpherePressureDevelopment
import Ericksen.SingleSheetDevelopment
import Ericksen.CylinderGramGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The regular unit-section trace data. Pressure regularity, balance,
and local constancy of Gram energy are required only at unit marks
of one single-valued Cartesian placement and pressure. -/
def unitSphereTraceData (F : V→V) (P : V→ℝ) (q : V) : Prop :=
  ∀ a,a≠q → centeredLogRadius q a=0 → ContDiffAt ℝ 1 P a ∧
    pressureBalances (pullMetric F) P a ∧ ∃ K,gramEnergy F =ᶠ[𝓝 a] fun _=>K

/-- Local Gram constancy and physical pressure balance are preserved by
agreement of the placement and pressure on Cartesian neighborhoods. -/
theorem section_stress_of_agreement {F A : V→V} {P B : V→ℝ} {a : V}
    (f : A =ᶠ[𝓝 a] F) (b : B =ᶠ[𝓝 a] P) (stress : ∃ K,gramEnergy F =ᶠ[𝓝 a] fun _=>K)
    (bal : pressureBalances (pullMetric F) P a) :
    (∃ K,gramEnergy A =ᶠ[𝓝 a] fun _=>K) ∧ pressureBalances (pullMetric A) B a := by
  have jac : chartJac A =ᶠ[𝓝 a] chartJac F:=by
    filter_upwards [f.eventuallyEq_nhds] with z h
    ext i j;exact DFunLike.congr_fun ((h.fun_comp (fun v : V=>v i)).fderiv_eq (𝕜:=ℝ)) (basisVector j)
  obtain ⟨K,hK⟩:=stress
  refine ⟨⟨K,?_⟩,?_⟩
  · filter_upwards [jac,hK] with z eq hz;simpa only [gramEnergy,eq] using hz
  · have metric : pullMetric A =ᶠ[𝓝 a] pullMetric F:=jac.mono fun z h=>by simp only [pullMetric,h]
    filter_upwards [Meridian.divergence_germ_congr metric,bal,b.eventuallyEq_nhds] with z eq hz hp
    exact ⟨hz.1.congr_of_eventuallyEq hp,fun i=>(congrFun eq i).trans ((hz.2 i).trans (DFunLike.congr_fun (hp.fderiv_eq (𝕜:=ℝ)) _).symm)⟩

/-- Every angular label, including an edge or pole label, is a mark on
the Cartesian section of zero measured time. -/
theorem unit_mark_zero_time (q : V) (U : Mat) (ou : U.transpose*U=1) (b : ℝ×ℝ) :
    regularShellMark q U b≠q ∧ centeredLogRadius q (regularShellMark q U b)=0 := by
  refine ⟨unit_mark_noncentral q U ou b,?_⟩
  rw [←spin_shell_zero q U 0 b];exact (spin_chart_radius q U 0 ou _).2

/-- Section data provide a global constant-slope pressure on the radial
development. The extended pressure agrees with the original pressure
as a Cartesian germ at every unit mark, and the trace inputs for the
angular energy theorem transfer to the extension. -/
theorem developed_section_pressure_inputs (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U : Mat)
    (cy : Y.field q=0) (cd : D.field p=0) (ou : U.transpose*U=1) (data : unitSpherePlacement F Y D q)
    (trace : unitSphereTraceData F P q) :
    let A:=unitSphereDevelopment F Y D q p
    ∃ k : ℝ,let B:=unitSpherePressure P Y q k
      puncturedPressureSlope B Y q k ∧ (∀ a,a≠q → centeredLogRadius q a=0 → B =ᶠ[𝓝 a] P) ∧
      ∀ z∈sphereWorkDomain,let a:=regularShellMark q U z
        (∃ K,gramEnergy A =ᶠ[𝓝 a] fun _=>K) ∧ pressureBalances (pullMetric A) B a := by
  intro A
  obtain ⟨k,slope⟩:=unit_pressure_slope_exists F P Y D q cy data (fun a na ua=>(trace a na ua).2.1)
  let B:=unitSpherePressure P Y q k
  have bp (a : V) (na : a≠q) (ua : centeredLogRadius q a=0) : B =ᶠ[𝓝 a] P:=
    unit_pressure_agrees F P Y D q a k cy na ua (data a na ua).1 (data a na ua).2.2 (trace a na ua).2.1 (slope a na ua)
  refine ⟨k,unit_pressure_global_slope P Y q k cy (fun a na ua=>(trace a na ua).1),bp,?_⟩
  intro z _
  obtain ⟨na,ua⟩:=unit_mark_zero_time q U ou z
  obtain ⟨rp,bal,constant⟩:=trace _ na ua
  obtain ⟨reg,_,law⟩:=data _ na ua
  exact section_stress_of_agreement (unit_development_agrees F Y D q p _ cy cd na ua
    (((reg.eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by decide)).and law)) (bp _ na ua) constant bal

end
end Ericksen.Plane.Dilation
