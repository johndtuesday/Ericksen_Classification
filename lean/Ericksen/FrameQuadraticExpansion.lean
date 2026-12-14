import Ericksen.GeometricQuadraticExpansion

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- Explicit sparse coefficients of the 27 particular first-jet quadrics. -/
def expandedFirst {A : Type*} [CommRing A] [Algebra ℝ A] (d : V) (x : Fin 9 → A) (s : Fin 27) : A :=
  match s.val with
  | 0 => (2 : ℝ) • (x 0 * x 1) + (1 : ℝ) • (x 0 * x 5) + ((-1) : ℝ) • (x 1 * x 8) + (((((d 1) - (d 2)))⁻¹ * ((-(d 0)) + (d 1))) : ℝ) • (x 3 * x 6) + (1 : ℝ) • (x 5 * x 8)
  | 1 => (1 : ℝ) • (x 1 * x 1) + (((((d 0) - (d 1)))⁻¹ * (((3 * (d 0)) / 4) - ((3 * (d 2)) / 4))) : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + ((-((d 0) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 1) - (d 2)))) : ℝ) • (x 3 * x 7) + ((((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * (((-((d 0) * (d 2))) / 4) + (((d 1) ^ 2) / 4))) : ℝ) • (x 4 * x 4) + ((((d 0) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 1) - (d 2))) / 2) : ℝ) • (x 4 * x 6) + ((((d 0) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 0) - (d 2))) / 4) : ℝ) • (x 6 * x 6)
  | 2 => (((((d 1) - (d 2)))⁻¹ * ((-(2 * (d 0))) + (2 * (d 1)))) : ℝ) • (x 0 * x 3) + (((((d 1) - (d 2)))⁻¹ * ((-(2 * (d 0))) + (2 * (d 1)))) : ℝ) • (x 1 * x 6) + (2 : ℝ) • (x 2 * x 5) + (((((d 1) - (d 2)))⁻¹ * ((-(2 * (d 0))) + (2 * (d 1)))) : ℝ) • (x 3 * x 8)
  | 3 => (1 : ℝ) • (x 0 * x 4) + (1 : ℝ) • (x 1 * x 3) + (2 : ℝ) • (x 3 * x 5)
  | 4 => (((((d 1) - (d 2)))⁻¹ * ((2 * (d 0)) - (2 * (d 2)))) : ℝ) • (x 0 * x 3) + (2 : ℝ) • (x 1 * x 4) + (((((d 1) - (d 2)))⁻¹ * ((2 * (d 0)) - (2 * (d 2)))) : ℝ) • (x 1 * x 6) + (((((d 1) - (d 2)))⁻¹ * ((2 * (d 0)) - (2 * (d 2)))) : ℝ) • (x 3 * x 8)
  | 5 => ((-((d 0) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 1) - (d 2)))) : ℝ) • (x 0 * x 8) + ((((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * (((-((d 0) * (d 1))) / 4) + (((d 2) ^ 2) / 4))) : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + ((((d 0) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 1) - (d 2))) / 2) : ℝ) • (x 2 * x 6) + (((((d 0) - (d 2)))⁻¹ * (((3 * (d 0)) / 4) - ((3 * (d 1)) / 4))) : ℝ) • (x 4 * x 4) + (1 : ℝ) • (x 5 * x 5) + ((((d 0) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 0) - (d 1))) / 4) : ℝ) • (x 6 * x 6)
  | 6 => (2 : ℝ) • (x 1 * x 6) + (2 : ℝ) • (x 5 * x 6)
  | 7 => ((-1) : ℝ) • (x 0 * x 4) + ((-1) : ℝ) • (x 1 * x 3) + (1 : ℝ) • (x 4 * x 8) + (1 : ℝ) • (x 5 * x 7)
  | 8 => (1 : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 2 * x 7) + (((((d 1) - (d 2)))⁻¹ * ((-(d 0)) + (d 1))) : ℝ) • (x 3 * x 6) + (1 : ℝ) • (x 5 * x 8)
  | 9 => ((-1) : ℝ) • (x 0 * x 0) + (((((d 0) - (d 1)))⁻¹ * (((3 * (d 1)) / 4) - ((3 * (d 2)) / 4))) : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 6) + ((-((d 1) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 0) - (d 2)))) : ℝ) • (x 3 * x 7) + ((((d 1) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 1) - (d 2))) / 4) : ℝ) • (x 4 * x 4) + ((((d 1) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((d 0) - (d 2))) / 2) : ℝ) • (x 4 * x 6) + ((((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((((d 0) ^ 2) / 4) - (((d 1) * (d 2)) / 4))) : ℝ) • (x 6 * x 6)
  | 11 => (((((d 0) - (d 2)))⁻¹ * ((2 * (d 0)) - (2 * (d 1)))) : ℝ) • (x 0 * x 4) + (((((d 0) - (d 2)))⁻¹ * ((2 * (d 0)) - (2 * (d 1)))) : ℝ) • (x 1 * x 7) + (2 : ℝ) • (x 2 * x 8) + (((((d 0) - (d 2)))⁻¹ * ((-(2 * (d 0))) + (2 * (d 1)))) : ℝ) • (x 5 * x 7)
  | 12 => (1 : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 6) + (1 : ℝ) • (x 3 * x 8) + (1 : ℝ) • (x 5 * x 6)
  | 13 => ((-2) : ℝ) • (x 0 * x 4) + (2 : ℝ) • (x 4 * x 8)
  | 14 => ((-1) : ℝ) • (x 1 * x 8) + ((-1) : ℝ) • (x 2 * x 3) + (((((d 1) - (d 2)))⁻¹ * ((-(d 0)) + (d 1))) : ℝ) • (x 3 * x 6) + (1 : ℝ) • (x 5 * x 8)
  | 15 => (((((d 0) - (d 2)))⁻¹ * ((-(2 * (d 1))) + (2 * (d 2)))) : ℝ) • (x 0 * x 4) + ((-2) : ℝ) • (x 0 * x 6) + (((((d 0) - (d 2)))⁻¹ * ((-(2 * (d 1))) + (2 * (d 2)))) : ℝ) • (x 1 * x 7) + (((((d 0) - (d 2)))⁻¹ * ((2 * (d 1)) - (2 * (d 2)))) : ℝ) • (x 5 * x 7)
  | 16 => ((-1) : ℝ) • (x 0 * x 7) + ((-1) : ℝ) • (x 1 * x 6) + (2 : ℝ) • (x 7 * x 8)
  | 17 => (((d 1) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 2))) : ℝ) • (x 1 * x 5) + ((((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * (((-((d 0) * (d 1))) / 4) + (((d 2) ^ 2) / 4))) : ℝ) • (x 2 * x 2) + (((-((d 1) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 2)))) / 2) : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + (((-((d 1) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 1)))) / 4) : ℝ) • (x 4 * x 4) + (((((d 1) - (d 2)))⁻¹ * (((-(3 * (d 0))) / 4) + ((3 * (d 1)) / 4))) : ℝ) • (x 6 * x 6) + (1 : ℝ) • (x 8 * x 8)
  | 20 => ((-2) : ℝ) • (x 2 * x 3) + ((-2) : ℝ) • (x 2 * x 7)
  | 21 => (((d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 0) - (d 1))) : ℝ) • (x 0 * x 8) + (((-((d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 1) - (d 2)))) / 4) : ℝ) • (x 2 * x 2) + (((-((d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((d 0) - (d 1)))) / 2) : ℝ) • (x 2 * x 6) + ((-1) : ℝ) • (x 3 * x 3) + (((((d 0) - (d 2)))⁻¹ * (((-(3 * (d 1))) / 4) + ((3 * (d 2)) / 4))) : ℝ) • (x 4 * x 4) + ((-1/2) : ℝ) • (x 4 * x 6) + ((((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((((d 0) ^ 2) / 4) - (((d 1) * (d 2)) / 4))) : ℝ) • (x 6 * x 6)
  | 22 => (((((d 1) - (d 2)))⁻¹ * ((-(2 * (d 0))) + (2 * (d 2)))) : ℝ) • (x 3 * x 6) + ((-2) : ℝ) • (x 4 * x 7)
  | 25 => (((d 2) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 1))) : ℝ) • (x 1 * x 5) + (((-((d 2) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 2)))) / 4) : ℝ) • (x 2 * x 2) + (((-((d 2) * ((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((d 0) - (d 1)))) / 2) : ℝ) • (x 2 * x 4) + ((((d 0))⁻¹ * (((d 1) - (d 2)))⁻¹ * (((-((d 0) * (d 2))) / 4) + (((d 1) ^ 2) / 4))) : ℝ) • (x 4 * x 4) + ((-1/2) : ℝ) • (x 4 * x 6) + (((((d 1) - (d 2)))⁻¹ * (((-(3 * (d 0))) / 4) + ((3 * (d 2)) / 4))) : ℝ) • (x 6 * x 6) + ((-1) : ℝ) • (x 7 * x 7)
  | _ => 0

private theorem realRow0 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 0=expandedFirst d x 0 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((x 0) * (x 5) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5)) - ((x 2) * (x 3) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3) * (d 2) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3)) + ((x 3) * (x 6) * (d 0) * (((d 1) - (d 2)))⁻¹) + ((x 4) * (x 7) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 5) * (x 8) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8))), (-((d 2) * (((d 1) - (d 2)))⁻¹ * (((x 3) * (x 6) * (d 0)) + ((x 4) * (x 7) * (d 1)))))]
  trans scalarHorner ((d 2))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-((d 2) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))), ((d 2) * ((d 1) - (d 2)) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow1 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 1=expandedFirst d x 1 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (d 0) * (((d 0) - (d 1)))⁻¹ * ((x 1) ^ 2)) - (4 * ((x 1) ^ 2)) + (3 * (d 2) * (((d 0) - (d 1)))⁻¹ * ((x 2) ^ 2)) + (2 * (x 2) * (x 4) * (d 0) * (((d 0) - (d 1)))⁻¹) - (2 * (x 2) * (x 4)) - (4 * (x 3) * (x 7) * (d 0) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹) + (4 * (x 3) * (x 7) * (d 0) * (((d 0) - (d 1)))⁻¹) + ((d 0) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) - ((d 0) * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) - (((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)) + (2 * (x 4) * (x 6) * (d 0) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹) - (2 * (x 4) * (x 6) * (d 0) * (((d 0) - (d 1)))⁻¹) + ((d 0) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2)) - ((d 0) * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2))) / 4), (((d 0) * (((d 0) - (d 1)))⁻¹ * ((-(4 * (d 1) * ((x 1) ^ 2))) - (3 * (d 2) * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 1)) + (((d 2))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(((d 0) * ((4 * (d 0) * (((d 0) - (d 1)))⁻¹ * ((x 1) ^ 2)) - (4 * (d 1) * (((d 0) - (d 1)))⁻¹ * ((x 1) ^ 2)) - (4 * ((x 1) ^ 2)) + (2 * (x 2) * (x 4) * (d 0) * (((d 0) - (d 1)))⁻¹) - (2 * (x 2) * (x 4) * (d 1) * (((d 0) - (d 1)))⁻¹) - (2 * (x 2) * (x 4)) + (4 * (x 3) * (x 7) * (d 0) * (((d 0) - (d 1)))⁻¹) - ((d 0) * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) - (2 * (x 4) * (x 6) * (d 0) * (((d 0) - (d 1)))⁻¹) - ((d 0) * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2)))) / 4), ((-((d 2) * (((d 0) - (d 1)))⁻¹ * ((d 0) ^ 2) * ((4 * (x 3) * (x 7)) - ((x 4) ^ 2) - (2 * (x 4) * (x 6)) - ((x 6) ^ 2)))) / 4)]
  trans scalarHorner ((d 2))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [((-((d 0) * (d 2) * ((2 * ((x 1) ^ 2)) + ((x 2) * (x 4))))) / 2), (((d 0) * (d 2) * ((d 0) - (d 1)) * ((2 * ((x 1) ^ 2)) + ((x 2) * (x 4)))) / 2)]
  trans scalarHorner (((d 0) - (d 1)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap01
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow2 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 2=expandedFirst d x 2 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (((x 1) * (x 4) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 5) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 2) * (x 5)))), (-(2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (((x 1) * (x 4) * (d 1)) + ((x 2) * (x 5) * (d 2)))))]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(2 * (x 2) * (x 5) * (d 0))), (2 * (x 2) * (x 5) * (d 0) * ((d 1) - (d 2)))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow3 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 3=expandedFirst d x 3 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow4 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 4=expandedFirst d x 4 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(-(2 * (((x 1) * (x 4) * (d 2) * (((d 1) - (d 2)))⁻¹) + ((x 1) * (x 4)) + ((x 2) * (x 5) * (d 2) * (((d 1) - (d 2)))⁻¹)))), (2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (((x 1) * (x 4) * (d 1)) + ((x 2) * (x 5) * (d 2))))]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(2 * (x 1) * (x 4) * (d 0))), (2 * (x 1) * (x 4) * (d 0) * ((d 1) - (d 2)))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow5 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 5=expandedFirst d x 5 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (x 0) * (x 8) * (d 0) * (d 1) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹) - (4 * (x 0) * (x 8) * (d 0) * (((d 0) - (d 2)))⁻¹) + ((d 0) * (d 1) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) - ((d 0) * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2)) + (2 * (x 2) * (x 4) * (d 0) * (((d 0) - (d 2)))⁻¹) - (2 * (x 2) * (x 4)) - (2 * (x 2) * (x 6) * (d 0) * (d 1) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹) + (2 * (x 2) * (x 6) * (d 0) * (((d 0) - (d 2)))⁻¹) + (3 * (d 1) * (((d 0) - (d 2)))⁻¹ * ((x 4) ^ 2)) + (4 * (d 0) * (((d 0) - (d 2)))⁻¹ * ((x 5) ^ 2)) - (4 * ((x 5) ^ 2)) + ((d 0) * (d 1) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2)) - ((d 0) * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2))) / 4), ((-((d 0) * (((d 0) - (d 2)))⁻¹ * ((-(((d 1))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2))) + (2 * (x 2) * (x 4) * (d 2)) + (3 * (d 1) * ((x 4) ^ 2)) + (4 * (d 2) * ((x 5) ^ 2))))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((-((d 0) * ((4 * (x 0) * (x 8) * (d 0) * (((d 0) - (d 2)))⁻¹) + ((d 0) * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 0) * (((d 0) - (d 2)))⁻¹) + (2 * (x 2) * (x 4) * (d 2) * (((d 0) - (d 2)))⁻¹) + (2 * (x 2) * (x 4)) - (2 * (x 2) * (x 6) * (d 0) * (((d 0) - (d 2)))⁻¹) - (4 * (d 0) * (((d 0) - (d 2)))⁻¹ * ((x 5) ^ 2)) + (4 * (d 2) * (((d 0) - (d 2)))⁻¹ * ((x 5) ^ 2)) + (4 * ((x 5) ^ 2)) + ((d 0) * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2))))) / 4), (((d 1) * (((d 0) - (d 2)))⁻¹ * ((d 0) ^ 2) * ((4 * (x 0) * (x 8)) + ((x 2) ^ 2) - (2 * (x 2) * (x 6)) + ((x 6) ^ 2))) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [((-((d 0) * (d 1) * (((x 2) * (x 4)) + (2 * ((x 5) ^ 2))))) / 2), (((d 0) * (d 1) * ((d 0) - (d 2)) * (((x 2) * (x 4)) + (2 * ((x 5) ^ 2)))) / 2)]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow6 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 6=expandedFirst d x 6 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow7 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 7=expandedFirst d x 7 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow8 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 8=expandedFirst d x 8 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((x 0) * (x 5) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5)) - ((x 2) * (x 3) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3) * (d 2) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3)) + ((x 3) * (x 6) * (d 0) * (((d 1) - (d 2)))⁻¹) + ((x 4) * (x 7) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 5) * (x 8) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8))), (-((d 2) * (((d 1) - (d 2)))⁻¹ * (((x 3) * (x 6) * (d 0)) + ((x 4) * (x 7) * (d 1)))))]
  trans scalarHorner ((d 2))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-((d 2) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))), ((d 2) * ((d 1) - (d 2)) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow9 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 9=expandedFirst d x 9 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((-(4 * (d 0) * (((d 0) - (d 1)))⁻¹ * ((x 0) ^ 2))) + (4 * (d 1) * (((d 0) - (d 1)))⁻¹ * ((x 0) ^ 2)) + (4 * ((x 0) ^ 2)) + (4 * (d 1) * (((d 0) - (d 1)))⁻¹ * ((x 1) ^ 2)) + (3 * (d 2) * (((d 0) - (d 1)))⁻¹ * ((x 2) ^ 2)) + (2 * (x 2) * (x 4) * (d 1) * (((d 0) - (d 1)))⁻¹) + (2 * (x 2) * (x 6) * (d 0) * (((d 0) - (d 1)))⁻¹) - (2 * (x 2) * (x 6) * (d 1) * (((d 0) - (d 1)))⁻¹) - (2 * (x 2) * (x 6)) - (4 * (x 3) * (x 7) * (d 1) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹) + (4 * (x 3) * (x 7) * (d 1) * (((d 0) - (d 1)))⁻¹) - (((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)) + ((d 1) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) - ((d 1) * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) + (2 * (x 4) * (x 6) * (d 1) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹) - (2 * (x 4) * (x 6) * (d 1) * (((d 0) - (d 1)))⁻¹) + ((d 1) * (d 2) * ((d 2))⁻¹ * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2)) - ((d 1) * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2))) / 4), (((d 0) * (((d 0) - (d 1)))⁻¹ * ((-(4 * (d 1) * ((x 1) ^ 2))) - (3 * (d 2) * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 1)) + (((d 2))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((-((d 0) * ((4 * (d 0) * (((d 0) - (d 1)))⁻¹ * ((x 0) ^ 2)) - (4 * (d 1) * (((d 0) - (d 1)))⁻¹ * ((x 0) ^ 2)) - (4 * ((x 0) ^ 2)) - (2 * (x 2) * (x 6) * (d 0) * (((d 0) - (d 1)))⁻¹) + (2 * (x 2) * (x 6) * (d 1) * (((d 0) - (d 1)))⁻¹) + (2 * (x 2) * (x 6)) - (4 * (x 3) * (x 7) * (d 1) * (((d 0) - (d 1)))⁻¹) + ((d 1) * (((d 0) - (d 1)))⁻¹ * ((x 4) ^ 2)) + (2 * (x 4) * (x 6) * (d 1) * (((d 0) - (d 1)))⁻¹) + ((d 1) * (((d 0) - (d 1)))⁻¹ * ((x 6) ^ 2))))) / 4), ((-((d 0) * (d 1) * (d 2) * (((d 0) - (d 1)))⁻¹ * ((4 * (x 3) * (x 7)) - ((x 4) ^ 2) - (2 * (x 4) * (x 6)) - ((x 6) ^ 2)))) / 4)]
  trans scalarHorner ((d 2))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(((d 0) * (d 2) * ((2 * ((x 0) ^ 2)) - ((x 2) * (x 6)))) / 2), ((-((d 0) * (d 2) * ((d 0) - (d 1)) * ((2 * ((x 0) ^ 2)) - ((x 2) * (x 6))))) / 2)]
  trans scalarHorner (((d 0) - (d 1)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap01
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow10 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 10=expandedFirst d x 10 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

private theorem realRow11 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 11=expandedFirst d x 11 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (((x 0) * (x 6) * (d 0) * (((d 0) - (d 2)))⁻¹) + ((x 2) * (x 8) * (d 0) * (((d 0) - (d 2)))⁻¹) - ((x 2) * (x 8)))), (-(2 * (d 1) * (((d 0) - (d 2)))⁻¹ * (((x 0) * (x 6) * (d 0)) + ((x 2) * (x 8) * (d 2)))))]
  trans scalarHorner ((d 1))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-(2 * (x 2) * (x 8) * (d 1))), (2 * (x 2) * (x 8) * (d 1) * ((d 0) - (d 2)))]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow12 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 12=expandedFirst d x 12 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow13 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 13=expandedFirst d x 13 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow14 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 14=expandedFirst d x 14 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((x 0) * (x 5) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 0) * (x 5)) - ((x 2) * (x 3) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3) * (d 2) * (((d 1) - (d 2)))⁻¹) + ((x 2) * (x 3)) + ((x 3) * (x 6) * (d 0) * (((d 1) - (d 2)))⁻¹) + ((x 4) * (x 7) * (d 1) * (((d 1) - (d 2)))⁻¹) + ((x 5) * (x 8) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((x 5) * (x 8))), (-((d 2) * (((d 1) - (d 2)))⁻¹ * (((x 3) * (x 6) * (d 0)) + ((x 4) * (x 7) * (d 1)))))]
  trans scalarHorner ((d 2))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-((d 2) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))), ((d 2) * ((d 1) - (d 2)) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8))))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow15 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 15=expandedFirst d x 15 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (((x 0) * (x 6) * (d 2) * (((d 0) - (d 2)))⁻¹) + ((x 0) * (x 6)) + ((x 2) * (x 8) * (d 2) * (((d 0) - (d 2)))⁻¹))), (-(2 * (d 1) * (((d 0) - (d 2)))⁻¹ * (((x 0) * (x 6) * (d 0)) + ((x 2) * (x 8) * (d 2)))))]
  trans scalarHorner ((d 1))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(2 * (x 0) * (x 6) * (d 1)), (-(2 * (x 0) * (x 6) * (d 1) * ((d 0) - (d 2))))]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow16 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 16=expandedFirst d x 16 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow17 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 17=expandedFirst d x 17 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (x 1) * (x 5) * (d 1) * (((d 1) - (d 2)))⁻¹) - ((d 1) * (((d 1) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 1) * (((d 1) - (d 2)))⁻¹) + (2 * (x 2) * (x 6) * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹) - (2 * (x 2) * (x 6) * (d 1) * (((d 1) - (d 2)))⁻¹) + (2 * (x 2) * (x 6)) - ((d 1) * (((d 1) - (d 2)))⁻¹ * ((x 4) ^ 2)) - (3 * (d 0) * (d 1) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2)) + (3 * (d 0) * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2)) - (4 * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2)) + (4 * (d 1) * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2)) - (4 * ((x 8) ^ 2))) / 4), ((-((((d 1) - (d 2)))⁻¹ * ((4 * (x 1) * (x 5) * (d 0) * (d 1)) - ((d 0) * (d 1) * ((x 2) ^ 2)) - ((d 1) * ((d 1))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2)) + (((x 2) ^ 2) * ((d 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 0) * (d 1)) - ((d 0) * (d 1) * ((x 4) ^ 2))))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(((-((((d 1) - (d 2)))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2))) - (2 * (x 2) * (x 6) * (d 0) * (d 1) * (((d 1) - (d 2)))⁻¹) + (2 * (x 2) * (x 6) * (d 0)) + (3 * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2) * ((d 0) ^ 2)) + (4 * (d 0) * (d 1) * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2)) - (4 * (d 0) * ((x 8) ^ 2))) / 4), ((-((d 1) * (((d 1) - (d 2)))⁻¹ * ((-(((x 2) ^ 2) * ((d 2) ^ 2))) - (2 * (x 2) * (x 6) * (d 0) * (d 2)) + (3 * ((x 6) ^ 2) * ((d 0) ^ 2)) + (4 * (d 0) * (d 2) * ((x 8) ^ 2))))) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(((d 0) * (d 1) * (((x 2) * (x 6)) - (2 * ((x 8) ^ 2)))) / 2), ((-((d 0) * (d 1) * ((d 1) - (d 2)) * (((x 2) * (x 6)) - (2 * ((x 8) ^ 2))))) / 2)]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow18 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 18=expandedFirst d x 18 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

private theorem realRow19 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 19=expandedFirst d x 19 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

private theorem realRow20 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 20=expandedFirst d x 20 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  all_goals try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  all_goals ring

private theorem realRow21 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 21=expandedFirst d x 21 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (x 0) * (x 8) * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹) - (4 * (x 0) * (x 8) * (d 2) * (((d 0) - (d 2)))⁻¹) + ((d 1) * (d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2)) - ((d 2) * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) + (2 * (x 2) * (x 4) * (d 2) * (((d 0) - (d 2)))⁻¹) - (2 * (x 2) * (x 6) * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹) + (2 * (x 2) * (x 6) * (d 2) * (((d 0) - (d 2)))⁻¹) - (4 * (d 0) * (((d 0) - (d 2)))⁻¹ * ((x 3) ^ 2)) + (4 * (d 2) * (((d 0) - (d 2)))⁻¹ * ((x 3) ^ 2)) + (4 * ((x 3) ^ 2)) + (3 * (d 1) * (((d 0) - (d 2)))⁻¹ * ((x 4) ^ 2)) - (2 * (x 4) * (x 6) * (d 0) * (((d 0) - (d 2)))⁻¹) + (2 * (x 4) * (x 6) * (d 2) * (((d 0) - (d 2)))⁻¹) + (2 * (x 4) * (x 6)) + (4 * (d 2) * (((d 0) - (d 2)))⁻¹ * ((x 5) ^ 2)) + ((d 1) * (d 2) * ((d 1))⁻¹ * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2)) - ((d 2) * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2))) / 4), ((-((d 0) * (((d 0) - (d 2)))⁻¹ * ((-(((d 1))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2))) + (2 * (x 2) * (x 4) * (d 2)) + (3 * (d 1) * ((x 4) ^ 2)) + (4 * (d 2) * ((x 5) ^ 2))))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((-((d 0) * ((4 * (x 0) * (x 8) * (d 2) * (((d 0) - (d 2)))⁻¹) + ((d 2) * (((d 0) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (2 * (x 2) * (x 6) * (d 2) * (((d 0) - (d 2)))⁻¹) + (4 * (d 0) * (((d 0) - (d 2)))⁻¹ * ((x 3) ^ 2)) - (4 * (d 2) * (((d 0) - (d 2)))⁻¹ * ((x 3) ^ 2)) - (4 * ((x 3) ^ 2)) + (2 * (x 4) * (x 6) * (d 0) * (((d 0) - (d 2)))⁻¹) - (2 * (x 4) * (x 6) * (d 2) * (((d 0) - (d 2)))⁻¹) - (2 * (x 4) * (x 6)) + ((d 2) * (((d 0) - (d 2)))⁻¹ * ((x 6) ^ 2))))) / 4), (((d 0) * (d 1) * (d 2) * (((d 0) - (d 2)))⁻¹ * ((4 * (x 0) * (x 8)) + ((x 2) ^ 2) - (2 * (x 2) * (x 6)) + ((x 6) ^ 2))) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(((d 0) * (d 1) * ((2 * ((x 3) ^ 2)) + ((x 4) * (x 6)))) / 2), ((-((d 0) * (d 1) * ((d 0) - (d 2)) * ((2 * ((x 3) ^ 2)) + ((x 4) * (x 6))))) / 2)]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow22 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 22=expandedFirst d x 22 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (((x 3) * (x 6) * (d 0) * (((d 1) - (d 2)))⁻¹) + ((x 4) * (x 7) * (d 2) * (((d 1) - (d 2)))⁻¹) + ((x 4) * (x 7)))), (-(2 * (d 2) * (((d 1) - (d 2)))⁻¹ * (((x 3) * (x 6) * (d 0)) + ((x 4) * (x 7) * (d 1)))))]
  trans scalarHorner ((d 2))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(2 * (x 4) * (x 7) * (d 2)), (-(2 * (x 4) * (x 7) * (d 2) * ((d 1) - (d 2))))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow23 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 23=expandedFirst d x 23 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

private theorem realRow24 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 24=expandedFirst d x 24 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

private theorem realRow25 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 25=expandedFirst d x 25 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]
  try simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (x 1) * (x 5) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((d 2) * (((d 1) - (d 2)))⁻¹ * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 2) * (((d 1) - (d 2)))⁻¹) + (2 * (x 2) * (x 6) * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹) - (2 * (x 2) * (x 6) * (d 2) * (((d 1) - (d 2)))⁻¹) - ((d 2) * (((d 1) - (d 2)))⁻¹ * ((x 4) ^ 2)) - (2 * (x 4) * (x 6) * (d 1) * (((d 1) - (d 2)))⁻¹) + (2 * (x 4) * (x 6) * (d 2) * (((d 1) - (d 2)))⁻¹) + (2 * (x 4) * (x 6)) - (3 * (d 0) * (d 1) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2)) + (3 * (d 0) * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2)) - (4 * (d 1) * (((d 1) - (d 2)))⁻¹ * ((x 7) ^ 2)) + (4 * (d 2) * (((d 1) - (d 2)))⁻¹ * ((x 7) ^ 2)) + (4 * ((x 7) ^ 2)) - (4 * (d 1) * (d 2) * ((d 1))⁻¹ * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2)) + (4 * (d 2) * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2))) / 4), ((-((d 2) * (((d 1) - (d 2)))⁻¹ * ((4 * (x 1) * (x 5) * (d 0)) - ((d 0) * ((x 2) ^ 2)) - ((d 1) * (d 2) * ((d 1))⁻¹ * ((x 2) ^ 2)) + ((d 2) * ((x 2) ^ 2)) - (2 * (x 2) * (x 4) * (d 0)) - ((d 0) * ((x 4) ^ 2))))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(((-((((d 1) - (d 2)))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2))) - (2 * (x 2) * (x 6) * (d 0) * (d 2) * (((d 1) - (d 2)))⁻¹) - (2 * (x 4) * (x 6) * (d 0) * (d 1) * (((d 1) - (d 2)))⁻¹) + (2 * (x 4) * (x 6) * (d 0) * (d 2) * (((d 1) - (d 2)))⁻¹) + (2 * (x 4) * (x 6) * (d 0)) + (3 * (((d 1) - (d 2)))⁻¹ * ((x 6) ^ 2) * ((d 0) ^ 2)) - (4 * (d 0) * (d 1) * (((d 1) - (d 2)))⁻¹ * ((x 7) ^ 2)) + (4 * (d 0) * (d 2) * (((d 1) - (d 2)))⁻¹ * ((x 7) ^ 2)) + (4 * (d 0) * ((x 7) ^ 2)) + (4 * (d 0) * (d 2) * (((d 1) - (d 2)))⁻¹ * ((x 8) ^ 2))) / 4), ((-((d 1) * (((d 1) - (d 2)))⁻¹ * ((-(((x 2) ^ 2) * ((d 2) ^ 2))) - (2 * (x 2) * (x 6) * (d 0) * (d 2)) + (3 * ((x 6) ^ 2) * ((d 0) ^ 2)) + (4 * (d 0) * (d 2) * ((x 8) ^ 2))))) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(((d 0) * (d 1) * (((x 4) * (x 6)) + (2 * ((x 7) ^ 2)))) / 2), ((-((d 0) * (d 1) * ((d 1) - (d 2)) * (((x 4) * (x 6)) + (2 * ((x 7) ^ 2))))) / 2)]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realRow26 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreFirst d x 26=expandedFirst d x 26 := by
  unfold fibreFirst
  rw [show fibreGeometry d x=expandedGeometry d x from funext (real_geometry_expansion d spec x)]
  dsimp [aRight,row,expandedGeometry,expandedFirst,smul_eq_mul]

/-- All 27 reconstructed particular quadrics at the actual spectrum. -/
theorem real_first_expansion (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) (s : Fin 27) :
    fibreFirst d x s=expandedFirst d x s := by
  fin_cases s
  · exact realRow0 d spec x
  · exact realRow1 d spec x
  · exact realRow2 d spec x
  · exact realRow3 d spec x
  · exact realRow4 d spec x
  · exact realRow5 d spec x
  · exact realRow6 d spec x
  · exact realRow7 d spec x
  · exact realRow8 d spec x
  · exact realRow9 d spec x
  · exact realRow10 d spec x
  · exact realRow11 d spec x
  · exact realRow12 d spec x
  · exact realRow13 d spec x
  · exact realRow14 d spec x
  · exact realRow15 d spec x
  · exact realRow16 d spec x
  · exact realRow17 d spec x
  · exact realRow18 d spec x
  · exact realRow19 d spec x
  · exact realRow20 d spec x
  · exact realRow21 d spec x
  · exact realRow22 d spec x
  · exact realRow23 d spec x
  · exact realRow24 d spec x
  · exact realRow25 d spec x
  · exact realRow26 d spec x

end
end Ericksen.Plane
