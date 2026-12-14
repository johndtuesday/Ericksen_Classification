import PaperClassification
import PaperExact
import PaperMinus
import PaperPlus
import PaperRadix
import PaperSweep
import PaperThird
import PaperTransverse
import PaperBalance
import PaperPolar
import PaperPencil
import PaperQuadratic
import PaperNormal
import PaperPivot
import PaperPolynomial
import PaperFinite
import ResidueReduction
import ProjectiveReduction
import FamilyReduction
import CoframeDimension
import ClassificationAssembly
import ComponentContact
import HeisenbergComponent
import ClosedPointContact
import CylinderCharts
import CylinderSurface
import InvariantScaling
import AuditTools

#auditLedger "integration/paper-map.tsv"

open Ericksen Local Frame Variable AppendixJ AppendixJ.Integration

/- Pin J.S1 and Theorem 10.1 with the original ideal and germ predicates.
The first statement deliberately imposes neither order nor unit product. -/
example {d : V} (p : ∀ i, 0 < d i) (inj : Function.Injective d) :
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ Ericksen.Frame.paperIdeal d) ≤ 3 :=
  paper_dimension p inj

example {d : V} (p : ∀ i, 0 < d i) (inj : Function.Injective d) :
    ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ (paperIdeal d).radical) ≤ 3 :=
  paper_krull_dimension p inj Ideal.le_radical

example : orderedSpectralDimensionBound := ordered_spectral_dimension

example (morrey : analyticConstraintInterior) {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (sf : ContDiffAt ℝ 3 (e : V → V) x) :
    finiteUniversal e x ↔ finiteListedGerm e x := finite_classification morrey hx sf

example {e : PartialHomeomorph V V} {x : V} : finiteListedGerm e x → finiteUniversal e x :=
  finite_universal_of_listed_germ

example {e : PartialHomeomorph V V} {x : V}
    (hx : x ∈ e.source) (an : AnalyticAt ℝ (e : V → V) x) :
    finiteUniversal e x ↔ finiteListedGerm e x := analytic_germ_classification hx an

example (c : Chart) (fixed : ¬tracePairVariesAt c) :
    incompressible c ↔ listed c := fixed_classification c fixed

/- Test the actual proof dependencies as well as the types. Morrey is
a quantified hypothesis, so an axiom inventory by itself cannot show
which branches use it. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for root in [``paper_dimension, ``ordered_spectral_dimension, ``fixed_classification,
      ``analytic_germ_classification, ``finite_classification, ``finite_universal_of_listed_germ] do
    let (_, result) := ((CollectAxioms.collect root).run env).run {}
    let has := result.visited.contains
    let needsBound := root != ``finite_universal_of_listed_germ
    let needsInterior := root == ``finite_classification
    for dep in [``Contact.sections, ``Contact.comparison, ``paper_coframe, ``exists_bracket_pivot] do
      unless has dep == needsBound do throwError "Unexpected dependency of {root} on {dep}"
    for dep in [``analyticConstraintInterior, ``mixed_of_analytic_constraint_interior] do
      unless has dep == needsInterior do throwError "Unexpected dependency of {root} on {dep}"
    if needsInterior then
      for dep in [``finite_incompressible_classification, ``ordered_spectral_dimension,
          ``ordered_dimension_from_endpoint_sections, ``finite_universal_of_listed_germ] do
        unless has dep do throwError "{root} did not use {dep}"
    logInfo m!"{root}: section proof {needsBound}, interior input {needsInterior}, axioms {result.axioms}."
