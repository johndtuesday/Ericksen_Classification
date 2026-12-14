import Ericksen.IncompressibleClassificationAssembly
import Ericksen.FiniteListedSufficiency

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Six independent trial pressures and a C³ germ with a topological
inverse already give a based listed realization under the two theorem
inputs. The inverse has no differentiability hypothesis. -/
theorem finite_listed_of_six_pressures (morrey : analyticConstraintInterior)
    (bound : orderedSpectralDimensionBound) {e : PartialHomeomorph V V} {x : V}
    (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) (six : finiteSixPressures e x) :
    finiteListedGerm e x := by
  obtain ⟨p,bal⟩:=finite_first_pressure hx sf six
  obtain ⟨c,b,f,g,iso⟩:=finite_chart_from_pressure (mixed_of_analytic_constraint_interior morrey) e hx sf six.1 bal
  obtain ⟨_,E⟩:=chart_strain_transfer f g
  have tests (i : Fin 6) : ∃ p,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords) := by
    rw [E,f,b];exact six.2 i
  have inc:=(incompressible_iff_six_trial_pressures c).mpr ⟨iso,tests⟩
  exact ⟨c,b,f,g,incompressible_necessity_of_interior_and_dimension morrey bound c inc⟩

/-- The local incompressible classification on the original C³
placement and topological inverse. Universal equilibrium includes unit
volume and quantifies over individual C³ stored energies. -/
theorem finite_incompressible_classification (morrey : analyticConstraintInterior)
    (bound : orderedSpectralDimensionBound) {e : PartialHomeomorph V V} {x : V}
    (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) :
    finiteUniversal e x ↔ finiteListedGerm e x :=
  ⟨fun u=>finite_listed_of_six_pressures morrey bound hx sf (finite_universal_gives_six u),
    finite_universal_of_listed_germ⟩

end
end Ericksen.Variable
