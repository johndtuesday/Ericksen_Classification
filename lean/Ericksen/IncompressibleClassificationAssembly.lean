import Ericksen.MarkedSpectralBranches
import Ericksen.PhysicalZeroTwistReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The remaining algebraic input is needed only at ordered, distinct,
positive squared stretches of product one. At each tuple it bounds the
transcendence degree of the seventeen-coordinate complex compatibility ring. -/
def orderedSpectralDimensionBound : Prop :=
  ∀ d : V,(∀ i,0<d i) → d 2<d 1 → d 1<d 0 → (∏ i,d i)=1 → DimensionBound d

/-- At locally constant invariants the physical chart is affine or F5.
A repeated or triple root uses the repeated-stretch theorem directly;
only the simple branch calls the dimension bound at its own spectrum. -/
theorem constant_invariants_geometric_return (c : Chart) (bound : markedFixedDimension c) (inc : incompressible c)
    (fixed : ∀ᶠ y in 𝓝 (placed c c.base.coords),tracePair (spatialB c y)=tracePair (spatialB c (placed c c.base.coords))) :
    Ericksen.Repeated.doubleListed c := by
  let B:=spatialB c (placed c c.base.coords)
  have sym : B.transpose=B:=by simp [B,spatialB,transpose_mul]
  rcases principal_multiplicity_frame B sym with ⟨Q,d,o,h,inj⟩|⟨Q,m,s,o,h⟩
  · obtain ⟨p,lo,hi⟩:=decreasing_principal_order inj
    obtain ⟨orth,diag⟩:=relabel_principal_frame o h p
    obtain ⟨pos,vol⟩:=marked_principal_values inc.1 orth diag
    have spectrum:=physical_fixed_spectrum_of_trace_pair inc.1 orth diag fixed
    exact Ericksen.OneTwist.simple_chart_geometric_return c inc pos (inj.comp p.injective) lo hi
      (bound _ pos lo hi vol spectrum) spectrum
  · exact repeated_mark_geometric_return inc fixed o h

/-- Local branch form of necessity. Analyticity is required only if the
invariants vary on every marked ball. The bound is required only for an
ordered simple spectrum actually realized as a locally fixed spectrum. -/
theorem listed_of_marked_branch_inputs {c : Chart} (inc : incompressible c)
    (an : tracePairVariesAt c → AnalyticAt ℝ (placed c) c.base.coords)
    (bound : markedFixedDimension c) : listed c := by
  by_cases vary : tracePairVariesAt c
  · obtain ⟨f,_,h⟩:=variable_return_of_marked_analytic inc (an vary) vary
    exact (listed_iff_exists_family c).mpr ⟨f,h⟩
  · unfold tracePairVariesAt at vary
    push_neg at vary
    obtain ⟨r,hr,eq⟩:=vary
    apply Ericksen.Repeated.listed_of_double_listed (constant_invariants_geometric_return c bound inc ?_)
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hr) fun y hy=>eq y hy _ (Metric.mem_ball_self hr)

/-- Full marked-chart necessity in Theorem 10.1, conditional on the
external analytic interior theorem and the ordered algebraic dimension
input. No spectrum, twist stratum, or frame is supplied. -/
theorem incompressible_necessity_of_interior_and_dimension (morrey : analyticConstraintInterior)
    (bound : orderedSpectralDimensionBound) : necessity := by
  intro c inc
  apply listed_of_marked_branch_inputs inc _ (fun d p lo hi vol _=>bound d p lo hi vol)
  intro _
  obtain ⟨p,_,hp,_⟩:=Ericksen.Local.Spectrum.linear_pressures c inc
  exact (physical_analytic_return (mixed_of_analytic_constraint_interior morrey) c p inc.1 hp).1

/-- Both directions of the physical incompressible classification at the
same marked chart. Only necessity uses the two explicit theorem inputs. -/
theorem incompressible_iff_listed_of_interior_and_dimension (morrey : analyticConstraintInterior)
    (bound : orderedSpectralDimensionBound) (c : Chart) : incompressible c ↔ listed c :=
  ⟨incompressible_necessity_of_interior_and_dimension morrey bound c,sufficiency_proved c⟩

end
end Ericksen.Variable
