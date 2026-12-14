import Ericksen.DevelopedPolarChartFamily
import Ericksen.PolarPressureCounterexample

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open scoped ContDiff

/-- Coordinates in the log-cylinder cover at angle, scaled radius and oriented height.
The sign parameter permits testing the negative polar ray in positive axial coordinates. -/
def polarPrismLabel (b sign : ℝ) (y : ℝ×(ℝ×ℝ)) : V :=
  ![Real.log (b*y.2.1),y.1,sign*y.2.2]

/-- The label map is smooth at positive radius, where its physical Cartesian position
is exactly the prescribed point in the oriented cylindrical slab. -/
theorem polar_prism_label_regular (b sign : ℝ) (y : ℝ×(ℝ×ℝ)) (p : 0<b*y.2.1) :
    ContDiffAt ℝ ∞ (polarPrismLabel b sign) y ∧ tubeLogPosition (polarPrismLabel b sign y)=cyl (b*y.2.1) y.1 (sign*y.2.2) := by
  refine ⟨?_,by simp [polarPrismLabel,tubeLogPosition,Real.exp_log p]⟩
  apply contDiffAt_pi.mpr;intro i;fin_cases i
  · exact (contDiffAt_const.mul (contDiffAt_fst.comp y contDiffAt_snd)).log p.ne'
  · exact contDiffAt_fst
  · exact contDiffAt_const.mul (contDiffAt_snd.comp y contDiffAt_snd)

/-- All three measured stresses on a prism, using its own physical representative at
each angular label. The axial shear includes the sign of the height coordinate. -/
def polarPrismRows {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (b sign : ℝ) (y : ℝ×(ℝ×ℝ)) : V :=
  let f:=g.frame (polarPrismLabel b sign y)
  let rows:=polarColumnReadings (materialProjectorStress d (placed f.chart) i) (b*y.2.1) y.1 (sign*y.2.2)
  ![rows 0,rows 1,sign*rows 2]

/-- On a joint neighborhood of every positive-radius prism mark, one fixed Cartesian
projector computes all three varying readings. This allows genuine derivatives in all
three variables even when the chosen representative changes discontinuously. -/
theorem polar_prism_rows_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (b sign : ℝ) (x : ℝ×(ℝ×ℝ)) (p : 0<b*x.2.1) :
    let f:=g.frame (polarPrismLabel b sign x)
    let T:=materialProjectorStress d (placed f.chart) i
    polarPrismRows g i b sign =ᶠ[𝓝 x] fun y=>
      let rows:=polarColumnReadings T (b*y.2.1) y.1 (sign*y.2.2)
      ![rows 0,rows 1,sign*rows 2] := by
  intro f T
  have lbl:=polar_prism_label_regular b sign x p
  have positive : ∀ᶠ y : ℝ×(ℝ×ℝ) in 𝓝 x,0<b*y.2.1:=((continuous_const.mul (continuous_fst.comp continuous_snd)).continuousAt).eventually (Ioi_mem_nhds p)
  filter_upwards [positive,lbl.1.continuousAt.eventually (g.coherent (polarPrismLabel b sign x))] with y py eq
  have stress:=(material_projector_force_germ d i eq).1.self_of_nhds
  rw [(polar_prism_label_regular b sign y py).2] at stress
  simp only [polarPrismRows,polarColumnReadings,stress,T,f]

/-- For one Cartesian stress the cylindrical readings are smooth in all three prism
variables whenever its entries are smooth at the physical point. -/
theorem fixed_cylindrical_readings_smooth (T : V→Mat) (b k : ℝ) (y : ℝ×(ℝ×ℝ))
    (reg : ∀ i j,ContDiffAt ℝ ∞ (fun x=>T x i j) (cyl (b*y.2.1) y.1 (k*y.2.2))) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>polarColumnReadings T (b*w.2.1) w.1 (k*w.2.2) j) y := by
  let m:=fun w : ℝ×(ℝ×ℝ)=>cyl (b*w.2.1) w.1 (k*w.2.2)
  have r : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>b*w.2.1):=contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have z : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>k*w.2.2):=contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  have co : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>Real.cos w.1):=Real.contDiff_cos.comp contDiff_fst
  have si : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>Real.sin w.1):=Real.contDiff_sin.comp contDiff_fst
  have cm : ContDiff ℝ ∞ m:=by apply contDiff_pi.mpr;intro a;fin_cases a;exact r.mul co;exact r.mul si;exact z
  have et (a : Fin 3) : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>tubeAngularUnit w.1 a):=by
    fin_cases a;exact si.neg;exact co;exact contDiff_const
  have er (a : Fin 3) : ContDiff ℝ ∞ (fun w : ℝ×(ℝ×ℝ)=>tubeRadialUnit w.1 a):=by
    fin_cases a;simpa [tubeRadialUnit,cyl] using co;simpa [tubeRadialUnit,cyl] using si;exact contDiff_const
  have col (a : Fin 3) : ContDiffAt ℝ ∞ (fun w=>(T (m w)).mulVec (tubeAngularUnit w.1) a) y:=
    by
    change ContDiffAt ℝ ∞ (fun w=>∑ j : Fin 3,T (m w) a j * tubeAngularUnit w.1 j) y
    exact ContDiffAt.sum (s:=Finset.univ) fun j _=>((reg a j).comp (g:=fun x=>T x a j) y cm.contDiffAt).mul (et j).contDiffAt
  fin_cases j
  · exact ContDiffAt.sum (s:=Finset.univ) fun a _=>(er a).contDiffAt.mul (col a)
  · exact ContDiffAt.sum (s:=Finset.univ) fun a _=>(et a).contDiffAt.mul (col a)
  · exact ContDiffAt.sum (s:=Finset.univ) fun a _=>contDiffAt_const.mul (col a)

/-- The measured prism entries are smooth at every positive radius. This is local
regularity of the physical stresses and does not assert uniform derivative estimates. -/
theorem polar_prism_rows_smooth {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i j : Fin 3) (b k : ℝ) (y : ℝ×(ℝ×ℝ)) (p : 0<b*y.2.1) :
    ContDiffAt ℝ ∞ (fun w=>polarPrismRows g i b k w j) y := by
  let f:=g.frame (polarPrismLabel b k y)
  have hx : cyl (b*y.2.1) y.1 (k*y.2.2)∈f.chart.source:=by
    rw [←(polar_prism_label_regular b k y p).2,←g.mark];exact f.chart.hasBase
  have smooth:=fixed_cylindrical_readings_smooth _ b k y (fun a c=>material_projector_smooth d f.chart i a c hx)
  apply ContDiffAt.congr_of_eventuallyEq _ ((polar_prism_rows_germ g i b k y p).fun_comp (fun v=>v j))
  fin_cases j
  · exact smooth 0
  · exact smooth 1
  · exact contDiffAt_const.mul (smooth 2)

end
end Ericksen.Plane.Dilation
