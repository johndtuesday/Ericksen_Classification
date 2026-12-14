import Ericksen.FiniteClassificationAssembly
import Ericksen.Compressible
import Ericksen.Affine

open Ericksen.Local Ericksen.Variable
open scoped ContDiff

/- Pin the exact two mathematical inputs and the category of marked placements. -/
example (morrey : analyticConstraintInterior)
    (dimension : ∀ d : V, (∀ i, 0 < d i) → d 2 < d 1 → d 1 < d 0 →
      (∏ i, d i) = 1 →
      Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ Ericksen.Frame.paperIdeal d) ≤ 3)
    {e : PartialHomeomorph V V} {x : V} (hx : x ∈ e.source)
    (smooth : ContDiffAt ℝ 3 (e : V → V) x) :
    finiteUniversal e x ↔ finiteListedGerm e x :=
  finite_incompressible_classification morrey dimension hx smooth

example (morrey : analyticConstraintInterior) (dimension : orderedSpectralDimensionBound)
    (c : Chart) : incompressible c ↔ listed c :=
  incompressible_iff_listed_of_interior_and_dimension morrey dimension c

/- Sufficiency needs no dimension or analytic regularity assumption. -/
example {e : PartialHomeomorph V V} {x : V} :
    finiteListedGerm e x → finiteUniversal e x := finite_universal_of_listed_germ

example (c : Chart) : compressible c ↔ affinePositive c :=
  ⟨compressibleAffine c, affineCompressible c⟩
