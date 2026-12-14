#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build AppendixJ AuditTools
lake env lean tests/Audit.lean
lake env lean tests/FreeMixing.lean
lake env lean tests/ConstantStates.lean
lake env lean tests/StationaryRays.lean
lake env lean tests/MovingCurve.lean
lake env lean tests/ScaleGeometry.lean
lake env lean tests/Coframe.lean
lake env lean tests/Slices.lean
lake env lean tests/Projective.lean
lake env lean tests/Residues.lean
lake env lean tests/Projection.lean
lake env lean tests/ProjectionMap.lean
lake env lean tests/Ramification.lean
lake env lean tests/Family.lean
lake env lean tests/Labels.lean
lake env lean tests/Invariant.lean
lake env lean tests/Jet.lean
lake env lean tests/Angles.lean
lake env lean tests/Pivots.lean
lake env lean tests/Normal.lean
lake env lean tests/Quadratics.lean
lake env lean tests/Pencil.lean
lake env lean tests/Polar.lean
lake env lean tests/Balance.lean
lake env lean tests/Transverse.lean
lake env lean tests/Third.lean
lake env lean tests/Sweep.lean
lake env lean tests/Radix.lean
lake env lean tests/Plus.lean
lake env lean tests/Minus.lean
lake env lean tests/Exact.lean
lake env lean tests/Ends.lean
lake env lean -s 131072 tests/Unmixed.lean
lake env lean -s 131072 tests/Axial.lean
lake env lean -s 131072 tests/Flash.lean
lake env lean -s 131072 tests/Arcs.lean
lake env lean -s 131072 tests/Clasp.lean
lake env lean -s 131072 tests/AllLabels.lean
if [[ -f ../verification/checks/cylinder-angle-relative/certificates/forms.json ]]; then
  python3 tests/check_angle_forms.py
fi
if [[ -d ../verification/checks/cylinder-endpoints-E4 ]]; then
  python3 tests/section_layouts.py | lake env lean --stdin
fi
python3 size.py
