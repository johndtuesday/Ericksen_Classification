#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
baseline_objs="${ERICKSEN_BASE_OLEANS:-../lean/.lake/build/lib/lean}"
modules=(ClassificationTarget ComponentContact HeisenbergComponent ClosedPointContact
  CylinderRows ScaleJetWitness CylinderMembership CylinderCharts CylinderSurface
  SpatialRank InvariantConeFamily InvariantScaling CoframeRecovery CoframeCircuit
  CoframeGeometry PaperSeeds PaperRows PaperJet PaperFinite PaperPolynomial PaperPivot PaperNormal PaperQuadratic PaperPencil PaperPolar PaperBalance PaperTransverse PaperThird PaperSweep PaperRadix PaperPlus PaperMinus PaperExact PaperDimension CoframeQuotient CoframeFamily CoframeIncidence CoframeDimension
  FamilyJacobian FamilyWeights FamilySections FamilyReduction FamilyDimension ProjectiveReduction ResidueReduction)
required=(FrameRank GradedCompatibilitySeeds WeightedPolynomialEvaluation FiniteBracketProjection AffineDimensionComparison QuotientFrameDerivations FramePatch)
case "${1:-}" in
  --rows)
    modules=(CoframeRecovery CoframeCircuit CoframeGeometry PaperSeeds PaperRows)
    required=(FrameRank GradedCompatibilitySeeds WeightedPolynomialEvaluation)
    ;;
  --coframe) ;;
  "") modules+=(ClassificationAssembly PaperClassification); required+=(FiniteClassificationAssembly FiniteNineCoefficientCriterion) ;;
  *) echo "Usage: bash integration/check.sh [--rows|--coframe]" >&2; exit 2 ;;
esac
for module in "${required[@]}"; do
  if [[ ! -s "$baseline_objs/Ericksen/$module.olean" ]]; then
    echo "Missing $module. Build the listed main targets or set ERICKSEN_BASE_OLEANS." >&2
    exit 1
  fi
done
baseline_objs="$(realpath "$baseline_objs")"
tangent=../verification/checks/symmetry-boundary/tangent.py
if [[ -f "$tangent" ]]; then python3 integration/check_minor_indices.py "$tangent"; fi
lake build AppendixJ AuditTools
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$baseline_objs:$(lake env printenv LEAN_PATH)"
for module in "${modules[@]}"; do
  echo "Checking $module"
  lean -s 131072 --root=integration -o "$tmp/$module.olean" "integration/$module.lean"
done
if [[ "${1:-}" == --rows ]]; then
  awk -F '\t' '$2 ~ /^integration\/(CoframeRecovery|CoframeCircuit|CoframeGeometry|PaperSeeds|PaperRows)\.lean$/' integration/paper-map.tsv > "$tmp/rows-body.tsv"
  { head -1 integration/paper-map.tsv; cat "$tmp/rows-body.tsv"; } > "$tmp/rows.tsv"
  for module in "${modules[@]}"; do grep -q "integration/$module.lean" "$tmp/rows.tsv"; done
  printf 'import PaperRows\nimport AuditTools\n#auditLedger "%s/rows.tsv"\nopen Ericksen.AppendixJ.Integration\n#print axioms paper_row_incidence\n#print axioms ordered_dimension_from_rows\n' "$tmp" | lean --stdin
  exit 0
fi
lean tests/ComplexSlot.lean
if [[ "${1:-}" == --coframe ]]; then
  awk -F '\t' '$2 != "integration/ClassificationAssembly.lean" && $2 != "integration/PaperClassification.lean"' integration/paper-map.tsv > "$tmp/coframe.tsv"
  printf 'import PaperDimension\nimport PaperExact\nimport PaperMinus\nimport PaperPlus\nimport PaperRadix\nimport PaperSweep\nimport PaperThird\nimport PaperTransverse\nimport PaperBalance\nimport PaperPolar\nimport PaperPencil\nimport ResidueReduction\nimport CylinderSurface\nimport AuditTools\n#auditLedger "%s/coframe.tsv"\nopen Ericksen.AppendixJ.Integration\n#print axioms paper_coverage\n#print axioms incidence_of_identities\n#print axioms ordered_dimension_of_identities\n#print axioms ordered_dimension_from_finite\n#print axioms ordered_dimension_from_polynomials\n#print axioms ordered_dimension_from_pivots\n#print axioms ordered_dimension_from_normal_rows\n#print axioms paper_quadratic_dimension\n#print axioms ordered_dimension_from_quadratics\n#print axioms paper_pencil_dimension\n#print axioms ordered_dimension_from_pencil\n#print axioms paper_polar_dimension\n#print axioms ordered_dimension_from_polar\n#print axioms paper_balance_dimension\n#print axioms ordered_dimension_from_balance\n#print axioms paper_transverse_dimension\n#print axioms ordered_dimension_from_transverse\n#print axioms paper_cylinder_dimensions\n#print axioms paper_finite_exceptional_set\n#print axioms paper_framed_dimension\n#print axioms ordered_dimension_from_frame_checks\n#print axioms paper_frame_contact\n#print axioms paper_third_dimension\n#print axioms ordered_dimension_from_third\n#print axioms paper_six_directions\n#print axioms incidence_from_one_center\n#print axioms progression_incidence\n#print axioms paper_sweep_dimension\n#print axioms paper_fixed_spectrum\n#print axioms paper_off_progression\n#print axioms paper_on_progression\n#print axioms ordered_dimension_from_sweep\n#print axioms ordered_dimension_from_sweep_formula\n#print axioms paper_cylinder_incidence\n#print axioms sample_incidence\n#print axioms dimension_iff_eighteen\n#print axioms ordered_dimension_from_sections\n#print axioms ordered_dimension_from_powers\n#print axioms reduced_count\n#print axioms reduced_incidence\n#print axioms dimension_iff_reduced\n#print axioms reduced_at_spectrum\n#print axioms ordered_dimension_from_reduced\n#print axioms coefficient_bound_at_spectrum\n#print axioms coefficient_bound_off_progression\n#print axioms coefficient_bound_on_progression\n#print axioms dimension_from_coefficients\n#print axioms ordered_dimension_from_coefficients\n#print axioms section_sample_count\n#print axioms section_sample_cylinder\n#print axioms section_sample_incidence\n#print axioms section_sample_incidence_krull\n#print axioms dimension_iff_samples\n#print axioms section_bound_at_spectrum\n#print axioms section_bound_off_progression\n#print axioms section_bound_on_progression\n#print axioms dimension_from_sections\n#print axioms ordered_dimension_from_endpoint_sections\n#print axioms paper_dimension\n' "$tmp" | lean -s 131072 --stdin
  lean --run tests/ReplayRadix.lean -- --coframe
  lean --run tests/ReplayPlus.lean -- --coframe
  lean --run tests/ReplayMinus.lean -- --coframe
  lean -s 131072 --run tests/ReplayExact.lean -- --coframe
else
  lean -s 131072 integration/Audit.lean
  if [[ -s "$baseline_objs/Ericksen.olean" && -f ../lean/results.tsv ]]; then
    # An additional union audit when the entire main project is present.
    { cat ../lean/results.tsv; tail -n +2 paper-map.tsv; tail -n +2 integration/paper-map.tsv; } > "$tmp/all.tsv"
    { printf 'import Ericksen\nimport AppendixJ\n'
      grep '^import ' integration/Audit.lean
      printf '#auditLedger "%s/all.tsv"\n' "$tmp"
    } | lean -s 131072 --stdin
  fi
fi
