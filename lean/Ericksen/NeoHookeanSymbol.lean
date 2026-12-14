import Ericksen.FixedMetric

namespace Ericksen.Repeated
open Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame

/-- The weighted principal matrix in B.18, with scalar Laplace symbol h
and pressure column minus u. Defined also over a polynomial coefficient ring. -/
def mixedSymbol {R : Type*} [CommRing R] (h : R) (u : Fin 3→R) : Matrix (Fin 4) (Fin 4) R :=
  !![h,0,0,-u 0; 0,h,0,-u 1; 0,0,h,-u 2; u 0,u 1,u 2,0]

/-- The full four-by-four determinant, retaining the pressure row and
its signs. The identity holds over every commutative ring. -/
theorem mixed_symbol_det {R : Type*} [CommRing R] (h : R) (u : Fin 3→R) :
    (mixedSymbol h u).det=h^2*dotProduct u u := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp [det_fin_three,mixedSymbol,submatrix_apply,dotProduct,Fin.sum_univ_three,Fin.succAbove,show ((3 : Fin 4) : ℕ)=3 by decide]
  ring

/-- A unit-determinant placement gradient has an injective cofactor on
covectors. This uses its actual adjugate transpose. -/
theorem physical_cofactor_injective {J : Mat} (vol : J.det=1) : Function.Injective (J.adjugate.transpose.mulVec) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp [det_adjugate,vol]

private theorem dot_pos {x : V} (h : x≠0) : 0<dotProduct x x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg (x i)) (fun z=>h (dotProduct_self_eq_zero.mp z.symm))

/-- Real ellipticity of the B.18 principal matrix at every nonzero
covector of a unit-determinant deformation gradient. -/
theorem neo_hookean_symbol_positive {J : Mat} (vol : J.det=1) {ξ : V} (nonzero : ξ≠0) :
    0<(mixedSymbol (dotProduct ξ ξ) (J.adjugate.transpose.mulVec ξ)).det := by
  rw [mixed_symbol_det]
  apply mul_pos (sq_pos_of_pos (dot_pos nonzero)) (dot_pos _)
  intro h
  exact nonzero (physical_cofactor_injective vol (h.trans (mulVec_zero _).symm))

/-- For independent real covectors, the quadratic pencil's Gram
discriminant is strictly positive in the convention ac − b². -/
theorem covector_gram_gap {x y : V} (ny : y≠0) (ind : ∀ k : ℝ,x≠k • y) :
    0<dotProduct x x * dotProduct y y-(dotProduct x y)^2 := by
  let a:=dotProduct x x;let b:=dotProduct x y;let c:=dotProduct y y
  have pc : 0<c:=dot_pos ny
  have hz:=dot_pos (sub_ne_zero.mpr (ind (b/c)))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_sub,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_comm y x] at hz
  change 0<a-(b/c)*b-((b/c)*b-(b/c)*((b/c)*c)) at hz
  change 0<a*c-b^2
  field_simp [pc.ne'] at hz
  nlinarith only [hz,pc]

end Ericksen.Repeated
