import PaperDimension
import ClassificationAssembly
import Ericksen.FiniteNineCoefficientCriterion

namespace Ericksen.AppendixJ.Integration
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian
open Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Variable
open Ericksen
open scoped ContDiff

/-- This is the exact proposition consumed by the original classification.
The order is supplied by the principal frame construction in that proof. -/
theorem ordered_spectral_dimension : Variable.orderedSpectralDimensionBound :=
  ordered_dimension_from_endpoint_sections Contact.sections

/-- For a marked chart it suffices to know analyticity of the placement
when the two invariants actually vary. -/
theorem classification_on_branches (c : Chart)
    (an : tracePairVariesAt c → AnalyticAt ℝ (placed c) c.base.coords) :
    incompressible c ↔ listed c :=
  ⟨fun inc => listed_of_marked_branch_inputs inc an
    (fun d p lo hi vol _ => ordered_spectral_dimension d p lo hi vol),sufficiency_proved c⟩

/-- In particular the entire constant-invariant case is independent
of the analytic interior theorem, including the fully twisting branch. -/
theorem fixed_classification (c : Chart) (fixed : ¬tracePairVariesAt c) :
    incompressible c ↔ listed c :=
  classification_on_branches c (fun varies => (fixed varies).elim)

theorem analytic_classification (c : Chart) (an : AnalyticAt ℝ (placed c) c.base.coords) :
    incompressible c ↔ listed c :=
  classification_on_branches c (fun _ => an)

/-- If analyticity is already known at the physical mark, the six tests
give a listed realization with the same placement and inverse. Construct
the smooth chart on a common neighborhood of analyticity and unit volume. -/
theorem analytic_germ_six {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (an : AnalyticAt ℝ (e : V → V) x) :
    finiteSixPressures e x ↔ finiteListedGerm e x := by
  refine ⟨?_,fun h => finite_universal_gives_six (finite_universal_of_listed_germ h)⟩
  intro six
  obtain ⟨U,sub,op,h⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) (an.eventually_analyticAt.and six.1))
  obtain ⟨c,b,_,_,f,g,iso⟩ := finite_analytic_chart e op h (fun _ z => (sub z).1)
    (fun _ z => (sub z).2.1) (fun _ z => (sub z).2.2)
  obtain ⟨_,E⟩ := chart_strain_transfer f g
  have tests (i : Fin 6) : ∃ p, pressureBalances (elastic c (sixTrialEnergy i)) p
      (placed c c.base.coords) := by
    rw [E,f,b]
    exact six.2 i
  have inc := (incompressible_iff_six_trial_pressures c).mpr ⟨iso,tests⟩
  have known : AnalyticAt ℝ (placed c) c.base.coords := by rw [f,b]; exact an
  exact ⟨c,b,f,g,(analytic_classification c known).mp inc⟩

theorem analytic_germ_classification {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (an : AnalyticAt ℝ (e : V → V) x) :
    finiteUniversal e x ↔ finiteListedGerm e x :=
  ⟨fun u => (analytic_germ_six hx an).mp (finite_universal_gives_six u),
    finite_universal_of_listed_germ⟩


variable (morrey : Variable.analyticConstraintInterior)
include morrey

theorem chart_classification (c : Chart) : incompressible c ↔ listed c :=
  incompressible_iff_listed_of_interior_and_dimension morrey ordered_spectral_dimension c

variable {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (sf : ContDiffAt ℝ 3 (e : V → V) x)
include hx sf

/-- Theorem 10.1 at the original mark, with the original placement and
topological inverse. Only the forward direction uses interior regularity. -/
theorem finite_classification : finiteUniversal e x ↔ finiteListedGerm e x :=
  finite_incompressible_classification morrey ordered_spectral_dimension hx sf

/-- Each trial has its own pressure. The unit determinant is included
in the six-test condition, exactly as in universal equilibrium. -/
theorem six_classification : finiteSixPressures e x ↔ finiteListedGerm e x :=
  ⟨finite_listed_of_six_pressures morrey ordered_spectral_dimension hx sf,
    fun h => finite_universal_gives_six (finite_universal_of_listed_germ h)⟩

/-- The corresponding criterion using the nine monomials. -/
theorem nine_classification :
    ((∀ᶠ z in 𝓝 x, (chartJac e z).det = 1) ∧
      ∀ k : Fin 9, ∃ p, pressureBalances (strainElastic (finiteSpatialStrain e)
        (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p (e x)) ↔
    finiteListedGerm e x :=
  (finite_universal_iff_nine_monomials e hx sf).symm.trans (finite_classification morrey hx sf)

end Ericksen.AppendixJ.Integration
