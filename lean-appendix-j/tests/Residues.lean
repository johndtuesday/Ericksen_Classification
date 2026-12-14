import AppendixJ.LowDimensionTrace
open Ericksen.AppendixJ MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K}

/-- The higher pole and exact term contribute nothing to the coefficient. -/
example (U : ResidueCoordinate O) (a : K) (c : ℂ) :
    U.coefficient (U.D a + algebraMap ℂ K c / (U.t : K) +
      algebraMap ℂ K 7 / (U.t : K)^(2+1)) = c := by
  rw [map_add,map_add,U.coefficient_exact,U.coefficient_simple,U.coefficient_higher _ 2 (by decide),
    zero_add,add_zero]

variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)
  (δ : Derivation ℂ K K)

/-- A nonzero residue at a single reading forces one at a different reading.
Here the residue functionals are constructed, including the global sum rule. -/
example (norm : δ (G.φ (X (F.T.s i))) = 1) (dim : G.CurveCharts)
    (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
      ∃ c : ℂ, algebraMap ℂ K c = a) (a : K) (y : ProjectiveReading Z)
    (nz : chartResidue F gen one i δ y a ≠ 0) :
    ∃ z, z ≠ y ∧ chartResidue F gen one i δ z a ≠ 0 := by
  classical
  by_contra! h
  let R := projectiveResidues F gen one i δ norm dim constant
  have zero := R.total a {y} (fun z hz => h z (by simpa using hz))
  rw [Finset.sum_singleton] at zero
  exact nz zero
