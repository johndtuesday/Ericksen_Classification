import Ericksen.MaterialSphereThreshold
import Ericksen.ClosedCircleBound

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Scalar readings around a closed curve in the rotating material ruler.
Each local parameter is read by an actual marked physical germ. Only
these paired readings are required to be periodic. -/
structure MaterialCircleReadings (d : V) (c : MaterialCircleBand) where
  bracket : ℝ → ℝ
  reciprocal : ℝ → ℝ
  period : ℝ
  positive : 0<period
  periodic : Function.Periodic (fun x=>(bracket x,reciprocal x)) period
  continuousBracket : Continuous bracket
  measured : ∀ x,∃ (f : BasedFrame d) (C : ℝ → V),MaterialCircleMark c f C ∧ bracket x=‖brackets f.state‖ ∧
    (fun t=>reciprocal (x+t)) =ᶠ[𝓝 0] materialSphereReading c f C

/-- One upper bound for the brackets on every coherent closed material
sphere curve with these fixed material band, force and acceleration
data. The bound precedes the readings, the period and the marked point. -/
theorem material_closed_circle_bound {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ M : ℝ,0<M ∧ ∀ a : MaterialCircleReadings d c,∀ x,a.bracket x<M := by
  obtain ⟨L,pl,test⟩:=material_sphere_threshold pos inj c 0
  obtain ⟨M,pm,large⟩:=material_sphere_threshold pos inj c (Real.sqrt L)
  refine ⟨max L M,pl.trans_le (le_max_left ..),?_⟩
  intro a
  have rows (x) (hx : L≤a.bracket x) :
      ContDiffAt ℝ 2 (fun u=>a.reciprocal (x+u)) 0 ∧ (a.reciprocal x)^2≤a.bracket x ∧
      (deriv (fun u=>a.reciprocal (x+u)) 0=0 → 0<deriv (deriv (fun u=>a.reciprocal (x+u))) 0) := by
    obtain ⟨f,C,ok,b,germ⟩:=a.measured x
    have eq : a.reciprocal x=materialSphereReading c f C 0:=by simpa only [add_zero] using germ.self_of_nhds
    obtain ⟨p,_,sq,sign⟩:=test f C ok (b ▸ hx)
    exact ⟨(material_sphere_regular c f C ok p).congr_of_eventuallyEq germ,by simpa only [eq,b] using sq,
      fun h=>germ.deriv.deriv_eq.symm ▸ sign (germ.deriv_eq ▸ h)⟩
  have bound:=periodic_high_set_maximum _ _ _ _ a.positive a.periodic a.continuousBracket
    (fun x hx=>(rows x hx).1) (fun x eq=>Real.le_sqrt_of_sq_le (eq ▸ (rows x eq.ge).2.1))
    (fun x hx=>(rows x hx.le).2.2)
  intro x
  apply lt_of_not_ge;intro hi
  obtain ⟨f,C,ok,b,germ⟩:=a.measured x
  have h:=(large f C ok (b ▸ (le_max_right L M).trans hi)).1
  have eq : a.reciprocal x=materialSphereReading c f C 0:=by simpa only [add_zero] using germ.self_of_nhds
  exact (not_lt_of_ge (bound x ((le_max_left L M).trans hi))) (eq.symm ▸ h)

end
end Ericksen.Plane.Dilation
