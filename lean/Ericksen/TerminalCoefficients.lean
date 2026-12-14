import Ericksen.BracketTauVariation
import Ericksen.ComplexCentralQuadrics

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- Entry table for the last two free columns in the second reconstruction. -/
def tauVelocityTable (r : ℝ) (t : Fin 2 → ℝ) (i : Fin 3) (k : Fin 6) : ℝ :=
  match i.val,k.val with
  | 0,1 => (1 : ℝ) * t 0 + (((-r) / 2) : ℝ) * t 1
  | 0,5 => (((-r) / 2) : ℝ) * t 1
  | 1,2 => (1 : ℝ) * t 0
  | 1,3 => (((-r) / 2) : ℝ) * t 1
  | 2,0 => (1 : ℝ) * t 0
  | 2,4 => (1 : ℝ) * t 1
  | _,_ => 0

/-- Read the actual two tau columns in each of three directions. -/
theorem tau_velocity_table (r : ℝ) (t : Fin 2 → ℝ) (i : Fin 3) (k : Fin 6) :
    tauQ r t i k=tauVelocityTable r t i k := by
  fin_cases i <;> fin_cases k
  · change row (zRow r 0) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 1) t=(1 : ℝ) * t 0 + (((-r) / 2) : ℝ) * t 1
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 2) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 3) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 4) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 5) t=(((-r) / 2) : ℝ) * t 1
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 6) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 7) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 8) t=(1 : ℝ) * t 0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 9) t=(((-r) / 2) : ℝ) * t 1
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 10) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 11) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 12) t=(1 : ℝ) * t 0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 13) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 14) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 15) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 16) t=(1 : ℝ) * t 1
    dsimp [zRow,row,smul_eq_mul] <;> ring
  · change row (zRow r 17) t=0
    dsimp [zRow,row,smul_eq_mul] <;> ring

private theorem mixedK32 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    bracketTauK d (centralVelocity r (tauQ r t 1) 1) t 32=expandedPolar d (kernelVelocity r (tauVelocityTable r t 1) 1) (kernelVelocity r (tauVelocityTable r t 1) 0) 14-expandedPolar d (kernelVelocity r (tauVelocityTable r t 1) 1) (kernelVelocity r (tauVelocityTable r t 1) 1) 5-((kernelVelocity r (tauVelocityTable r t 1) 1) 0*(kernelVelocity r (tauVelocityTable r t 1) 0) 5+(kernelVelocity r (tauVelocityTable r t 1) 1) 1*(kernelVelocity r (tauVelocityTable r t 1) 1) 5+(kernelVelocity r (tauVelocityTable r t 1) 1) 2*(kernelVelocity r (tauVelocityTable r t 1) 2) 5) := by
  let r:=ratio d
  change firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 0) 14-firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 1) 5-(∑ m : Fin 3,centralVelocity r (tauQ r t 1) 1 (idx (0 : Fin 3) m)*centralVelocity r (tauQ r t 1) m 5)=_
  rw [Fin.sum_univ_three]
  change firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 0) 14-firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 1) 5-((centralVelocity r (tauQ r t 1) 1) 0*(centralVelocity r (tauQ r t 1) 0) 5+(centralVelocity r (tauQ r t 1) 1) 1*(centralVelocity r (tauQ r t 1) 1) 5+(centralVelocity r (tauQ r t 1) 1) 2*(centralVelocity r (tauQ r t 1) 2) 5)=_
  have vel (q : Fin 6 → ℝ) : centralVelocity r q=kernelVelocity r q := funext (fun i => funext (central_velocity_table r q i))
  have z : tauQ r t=tauVelocityTable r t := funext (fun i => funext (tau_velocity_table r t i))
  simp only [real_polar_table d spec,vel,z] <;> rfl

private theorem mixedK42 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    bracketTauK d (centralVelocity r (tauQ r t 1) 1) t 42=expandedPolar d (kernelVelocity r (tauVelocityTable r t 1) 1) (kernelVelocity r (tauVelocityTable r t 1) 0) 24-expandedPolar d (kernelVelocity r (tauVelocityTable r t 1) 1) (kernelVelocity r (tauVelocityTable r t 1) 2) 6-((kernelVelocity r (tauVelocityTable r t 1) 1) 3*(kernelVelocity r (tauVelocityTable r t 1) 0) 6+(kernelVelocity r (tauVelocityTable r t 1) 1) 4*(kernelVelocity r (tauVelocityTable r t 1) 1) 6+(kernelVelocity r (tauVelocityTable r t 1) 1) 5*(kernelVelocity r (tauVelocityTable r t 1) 2) 6) := by
  let r:=ratio d
  change firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 0) 24-firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 2) 6-(∑ m : Fin 3,centralVelocity r (tauQ r t 1) 1 (idx (1 : Fin 3) m)*centralVelocity r (tauQ r t 1) m 6)=_
  rw [Fin.sum_univ_three]
  change firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 0) 24-firstPolar d (centralVelocity r (tauQ r t 1) 1) (centralVelocity r (tauQ r t 1) 2) 6-((centralVelocity r (tauQ r t 1) 1) 3*(centralVelocity r (tauQ r t 1) 0) 6+(centralVelocity r (tauQ r t 1) 1) 4*(centralVelocity r (tauQ r t 1) 1) 6+(centralVelocity r (tauQ r t 1) 1) 5*(centralVelocity r (tauQ r t 1) 2) 6)=_
  have vel (q : Fin 6 → ℝ) : centralVelocity r q=kernelVelocity r q := funext (fun i => funext (central_velocity_table r q i))
  have z : tauQ r t=tauVelocityTable r t := funext (fun i => funext (tau_velocity_table r t i))
  simp only [real_polar_table d spec,vel,z] <;> rfl

/-- The full scalar central acceleration in direction 1, row 14, including both the q-quadratic and bracket-tau terms. -/
theorem terminal_coefficient_14 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    (r+1)*(2*centralResidual d (tauQ r t 1) 14+thirdProject r (bracketTauK d (centralVelocity r (tauQ r t 1) 1) t) 14)=(24 * ((t 0) ^ 2)) := by
  let r:=ratio d
  let q:=tauQ r t 1
  let K:=bracketTauK d (centralVelocity r q 1) t
  change (r+1)*(2*centralResidual d q 14+thirdResidualOn r K 14)=_
  rw [mul_add,←mul_assoc,mul_comm (r+1) 2,mul_assoc,real_central_row_14 d spec q,third_residual_row_14 r (ratio_units spec).1 (ratio_units spec).2]
  dsimp only [K,q,r]
  simp only [mixedK32 d spec t, mixedK42 d spec t]
  simp only [tau_velocity_table]
  dsimp [kernelVelocity,expandedPolar,tauVelocityTable]
  have same : ratio d=r := rfl
  try simp only [same]
  obtain ⟨nr,ng⟩:=ratio_units spec
  have relation : r*(d 1-d 2)-(d 0-d 1)=0 := by dsimp [r,ratio]; rw [div_mul_cancel₀ _ spec.gap12,sub_self]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (t 0) * ((-((d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2))) + (2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) - ((d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 1)) + (2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 0)) + ((d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) + ((d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 1)) - (2 * (d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 0)) + (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 3)) - (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 0) * (r ^ 2)) + (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) - (((r + 1))⁻¹ * (t 1) * (r ^ 2)) + (2 * ((r + 1))⁻¹ * r * (t 0)) - (((r + 1))⁻¹ * r * (t 1)) + (2 * ((r + 1))⁻¹ * (t 0)) - (4 * (t 0)))), (-(4 * (((d 0) - (d 2)))⁻¹ * (r)⁻¹ * (((r + 1))⁻¹ ^ 2) * ((t 0) ^ 2) * (r + 1) * (((d 0) ^ 2) - ((d 0) * (d 1) * (r ^ 2)) - (2 * (d 0) * (d 1) * r) - ((d 0) * (d 1)) + (2 * (d 0) * (d 2) * r) + (((d 2) ^ 2) * (r ^ 2)))))]
  trans scalarHorner ((d 1))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(2 * (d 1) * (t 0) * ((-((d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2))) + (2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) - ((d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 1)) + (2 * (d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 0)) + ((d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) + ((d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 1)) - (2 * (d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹ * ((r + 1))⁻¹ * (t 0)) + (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 3)) - (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 0) * (r ^ 2)) + (2 * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) - (((r + 1))⁻¹ * (t 1) * (r ^ 2)) + (2 * ((r + 1))⁻¹ * r * (t 0)) - (((r + 1))⁻¹ * r * (t 1)) + (2 * ((r + 1))⁻¹ * (t 0)) - (4 * (t 0)))), (-(4 * (r)⁻¹ * (((r + 1))⁻¹ ^ 2) * ((t 0) ^ 2) * (r + 1) * (((d 0) ^ 2) - ((d 0) * (d 1) * (r ^ 2)) - (2 * (d 0) * (d 1) * r) - ((d 0) * (d 1)) + (2 * (d 0) * (d 2) * r) + (((d 2) ^ 2) * (r ^ 2)))))]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(-(2 * (t 0) * ((2 * (r)⁻¹ * r * (t 0) * ((d 0) ^ 2) * (((r + 1))⁻¹ ^ 2)) + (2 * (r)⁻¹ * (t 0) * ((d 0) ^ 2) * (((r + 1))⁻¹ ^ 2)) - (2 * (d 0) * (d 1) * (r)⁻¹ * (t 0) * (((r + 1))⁻¹ ^ 2) * (r ^ 3)) - (6 * (d 0) * (d 1) * (r)⁻¹ * (t 0) * (((r + 1))⁻¹ ^ 2) * (r ^ 2)) - (6 * (d 0) * (d 1) * (r)⁻¹ * r * (t 0) * (((r + 1))⁻¹ ^ 2)) - (2 * (d 0) * (d 1) * (r)⁻¹ * (t 0) * (((r + 1))⁻¹ ^ 2)) - (2 * (d 0) * (d 1) * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 3)) + (2 * (d 0) * (d 1) * (r)⁻¹ * ((r + 1))⁻¹ * (t 0) * (r ^ 2)) - (2 * (d 0) * (d 1) * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) + (2 * (d 0) * (d 1) * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) + ((d 0) * (d 1) * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (d 0) * (d 1) * ((r + 1))⁻¹ * r * (t 0)) + ((d 0) * (d 1) * ((r + 1))⁻¹ * r * (t 1)) - (2 * (d 0) * (d 1) * ((r + 1))⁻¹ * (t 0)) + (4 * (d 0) * (d 1) * (t 0)) + (4 * (d 0) * (d 2) * (r)⁻¹ * (t 0) * (((r + 1))⁻¹ ^ 2) * (r ^ 2)) + (4 * (d 0) * (d 2) * (r)⁻¹ * r * (t 0) * (((r + 1))⁻¹ ^ 2)) + (2 * (d 1) * (d 2) * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 3)) - (2 * (d 1) * (d 2) * (r)⁻¹ * ((r + 1))⁻¹ * (t 0) * (r ^ 2)) + (2 * (d 1) * (d 2) * (r)⁻¹ * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) - (2 * (d 1) * (d 2) * (r)⁻¹ * ((r + 1))⁻¹ * r * (t 0)) - ((d 1) * (d 2) * ((r + 1))⁻¹ * (t 1) * (r ^ 2)) + (2 * (d 1) * (d 2) * ((r + 1))⁻¹ * r * (t 0)) - ((d 1) * (d 2) * ((r + 1))⁻¹ * r * (t 1)) + (2 * (d 1) * (d 2) * ((r + 1))⁻¹ * (t 0)) - (4 * (d 1) * (d 2) * (t 0)) + (2 * (r)⁻¹ * (t 0) * ((d 2) ^ 2) * (((r + 1))⁻¹ ^ 2) * (r ^ 3)) + (2 * (r)⁻¹ * (t 0) * ((d 2) ^ 2) * (((r + 1))⁻¹ ^ 2) * (r ^ 2))))), (2 * (d 1) * (r)⁻¹ * ((r + 1))⁻¹ * (t 0) * (r + 1) * ((d 0) - (d 1)) * ((d 0) - (d 2)) * ((-(r * (t 1))) + (2 * (t 0))))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  let cs3 : List ℝ := [(2 * (d 1) * (t 0) * ((d 0) - (d 2)) * ((d 1) - (d 2)) * ((-(((r + 1))⁻¹ * (t 1) * (r ^ 2))) + (2 * ((r + 1))⁻¹ * r * (t 0)) - (((r + 1))⁻¹ * r * (t 1)) + (2 * ((r + 1))⁻¹ * (t 0)) - (4 * (t 0)))), (-(2 * ((r + 1))⁻¹ * (t 0) * (r + 1) * ((2 * (d 1) * ((r + 1))⁻¹ * (t 0) * ((d 0) ^ 2)) + ((d 1) * r * (t 1) * ((d 0) ^ 2)) - (2 * (d 1) * (t 0) * ((d 0) ^ 2)) - (2 * (d 2) * ((r + 1))⁻¹ * (t 0) * ((d 0) ^ 2)) - (2 * (d 0) * ((r + 1))⁻¹ * (t 0) * ((d 1) ^ 2) * (r ^ 2)) - (4 * (d 0) * ((r + 1))⁻¹ * r * (t 0) * ((d 1) ^ 2)) - (2 * (d 0) * ((r + 1))⁻¹ * (t 0) * ((d 1) ^ 2)) - (2 * (d 0) * (t 1) * ((d 1) ^ 2) * (r ^ 2)) + (2 * (d 0) * r * (t 0) * ((d 1) ^ 2)) - ((d 0) * r * (t 1) * ((d 1) ^ 2)) + (2 * (d 0) * (t 0) * ((d 1) ^ 2)) + (2 * (d 0) * (d 1) * (d 2) * ((r + 1))⁻¹ * (t 0) * (r ^ 2)) + (8 * (d 0) * (d 1) * (d 2) * ((r + 1))⁻¹ * r * (t 0)) + (2 * (d 0) * (d 1) * (d 2) * ((r + 1))⁻¹ * (t 0)) + (2 * (d 0) * (d 1) * (d 2) * (t 1) * (r ^ 2)) - (2 * (d 0) * (d 1) * (d 2) * r * (t 0)) - ((d 0) * (d 1) * (d 2) * r * (t 1)) + (2 * (d 0) * (d 1) * (d 2) * (t 0)) - (4 * (d 0) * ((r + 1))⁻¹ * r * (t 0) * ((d 2) ^ 2)) + (2 * (d 2) * (t 1) * ((d 1) ^ 2) * (r ^ 2)) - (2 * (d 2) * r * (t 0) * ((d 1) ^ 2)) + ((d 2) * r * (t 1) * ((d 1) ^ 2)) - (2 * (d 2) * (t 0) * ((d 1) ^ 2)) + (2 * (d 1) * ((r + 1))⁻¹ * (t 0) * ((d 2) ^ 2) * (r ^ 2)) - (2 * (d 1) * (t 1) * ((d 2) ^ 2) * (r ^ 2)) + (2 * (d 1) * r * (t 0) * ((d 2) ^ 2)) - (2 * ((r + 1))⁻¹ * (t 0) * ((d 2) ^ 3) * (r ^ 2)))))]
  trans scalarHorner (r)⁻¹ cs3
  · dsimp [cs3,scalarHorner]; ring
  apply scalar_horner_zero nr
  dsimp only [cs3,clearedHorner,List.length_cons,List.length_nil]
  let cs4 : List ℝ := [(-(8 * (d 1) * r * ((t 0) ^ 2) * ((d 0) - (d 2)) * ((d 1) - (d 2)))), (2 * (d 1) * (t 0) * (r + 1) * ((d 0) - (d 2)) * ((-((d 0) * r * (t 1))) + (2 * (d 0) * (t 0)) + ((d 1) * (t 1) * (r ^ 2)) + ((d 1) * r * (t 1)) - (2 * (d 1) * (t 0)) - ((d 2) * (t 1) * (r ^ 2)))), (-(4 * ((t 0) ^ 2) * (r + 1) * ((d 1) - (d 2)) * (((d 0) ^ 2) - ((d 0) * (d 1) * (r ^ 2)) - (2 * (d 0) * (d 1) * r) - ((d 0) * (d 1)) + (2 * (d 0) * (d 2) * r) + (((d 2) ^ 2) * (r ^ 2)))))]
  trans scalarHorner ((r + 1))⁻¹ cs4
  · dsimp [cs4,scalarHorner]; ring
  apply scalar_horner_zero ng
  dsimp only [cs4,clearedHorner,List.length_cons,List.length_nil]
  linear_combination ((-(2 * (t 0) * (r + 1) * ((-((d 0) * (d 1) * (t 1) * (r ^ 2))) + (2 * (d 0) * (d 1) * r * (t 0)) - ((d 0) * (d 1) * r * (t 1)) + (2 * (d 0) * (d 2) * (t 0)) + ((d 1) * (d 2) * (t 1) * (r ^ 2)) - (4 * (d 1) * (d 2) * r * (t 0)) + ((d 1) * (d 2) * r * (t 1)) - (2 * (d 1) * (d 2) * (t 0)) + (2 * r * (t 0) * ((d 2) ^ 2)))))) * relation

private theorem mixedK56 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    bracketTauK d (centralVelocity r (tauQ r t 2) 2) t 56=expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 0) 11-expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 1) 2-((kernelVelocity r (tauVelocityTable r t 2) 2) 0*(kernelVelocity r (tauVelocityTable r t 2) 0) 2+(kernelVelocity r (tauVelocityTable r t 2) 2) 1*(kernelVelocity r (tauVelocityTable r t 2) 1) 2+(kernelVelocity r (tauVelocityTable r t 2) 2) 2*(kernelVelocity r (tauVelocityTable r t 2) 2) 2) := by
  let r:=ratio d
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 11-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 2-(∑ m : Fin 3,centralVelocity r (tauQ r t 2) 2 (idx (0 : Fin 3) m)*centralVelocity r (tauQ r t 2) m 2)=_
  rw [Fin.sum_univ_three]
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 11-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 2-((centralVelocity r (tauQ r t 2) 2) 0*(centralVelocity r (tauQ r t 2) 0) 2+(centralVelocity r (tauQ r t 2) 2) 1*(centralVelocity r (tauQ r t 2) 1) 2+(centralVelocity r (tauQ r t 2) 2) 2*(centralVelocity r (tauQ r t 2) 2) 2)=_
  have vel (q : Fin 6 → ℝ) : centralVelocity r q=kernelVelocity r q := funext (fun i => funext (central_velocity_table r q i))
  have z : tauQ r t=tauVelocityTable r t := funext (fun i => funext (tau_velocity_table r t i))
  simp only [real_polar_table d spec,vel,z] <;> rfl

private theorem mixedK58 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    bracketTauK d (centralVelocity r (tauQ r t 2) 2) t 58=expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 0) 13-expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 1) 4-((kernelVelocity r (tauVelocityTable r t 2) 2) 0*(kernelVelocity r (tauVelocityTable r t 2) 0) 4+(kernelVelocity r (tauVelocityTable r t 2) 2) 1*(kernelVelocity r (tauVelocityTable r t 2) 1) 4+(kernelVelocity r (tauVelocityTable r t 2) 2) 2*(kernelVelocity r (tauVelocityTable r t 2) 2) 4) := by
  let r:=ratio d
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 13-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 4-(∑ m : Fin 3,centralVelocity r (tauQ r t 2) 2 (idx (0 : Fin 3) m)*centralVelocity r (tauQ r t 2) m 4)=_
  rw [Fin.sum_univ_three]
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 13-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 4-((centralVelocity r (tauQ r t 2) 2) 0*(centralVelocity r (tauQ r t 2) 0) 4+(centralVelocity r (tauQ r t 2) 2) 1*(centralVelocity r (tauQ r t 2) 1) 4+(centralVelocity r (tauQ r t 2) 2) 2*(centralVelocity r (tauQ r t 2) 2) 4)=_
  have vel (q : Fin 6 → ℝ) : centralVelocity r q=kernelVelocity r q := funext (fun i => funext (central_velocity_table r q i))
  have z : tauQ r t=tauVelocityTable r t := funext (fun i => funext (tau_velocity_table r t i))
  simp only [real_polar_table d spec,vel,z] <;> rfl

private theorem mixedK60 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    bracketTauK d (centralVelocity r (tauQ r t 2) 2) t 60=expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 0) 15-expandedPolar d (kernelVelocity r (tauVelocityTable r t 2) 2) (kernelVelocity r (tauVelocityTable r t 2) 1) 6-((kernelVelocity r (tauVelocityTable r t 2) 2) 0*(kernelVelocity r (tauVelocityTable r t 2) 0) 6+(kernelVelocity r (tauVelocityTable r t 2) 2) 1*(kernelVelocity r (tauVelocityTable r t 2) 1) 6+(kernelVelocity r (tauVelocityTable r t 2) 2) 2*(kernelVelocity r (tauVelocityTable r t 2) 2) 6) := by
  let r:=ratio d
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 15-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 6-(∑ m : Fin 3,centralVelocity r (tauQ r t 2) 2 (idx (0 : Fin 3) m)*centralVelocity r (tauQ r t 2) m 6)=_
  rw [Fin.sum_univ_three]
  change firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 0) 15-firstPolar d (centralVelocity r (tauQ r t 2) 2) (centralVelocity r (tauQ r t 2) 1) 6-((centralVelocity r (tauQ r t 2) 2) 0*(centralVelocity r (tauQ r t 2) 0) 6+(centralVelocity r (tauQ r t 2) 2) 1*(centralVelocity r (tauQ r t 2) 1) 6+(centralVelocity r (tauQ r t 2) 2) 2*(centralVelocity r (tauQ r t 2) 2) 6)=_
  have vel (q : Fin 6 → ℝ) : centralVelocity r q=kernelVelocity r q := funext (fun i => funext (central_velocity_table r q i))
  have z : tauQ r t=tauVelocityTable r t := funext (fun i => funext (tau_velocity_table r t i))
  simp only [real_polar_table d spec,vel,z] <;> rfl

/-- The full scalar central acceleration in direction 2, row 22, including both the q-quadratic and bracket-tau terms. -/
theorem terminal_coefficient_22 (d : V) (spec : Spectrum d) (t : Fin 2 → ℝ) :
    let r:=ratio d
    (r+1)*(2*centralResidual d (tauQ r t 2) 22+thirdProject r (bracketTauK d (centralVelocity r (tauQ r t 2) 2) t) 22)=(6 * r * ((t 1) ^ 2) * (r + 1)) := by
  let r:=ratio d
  let q:=tauQ r t 2
  let K:=bracketTauK d (centralVelocity r q 2) t
  change (r+1)*(2*centralResidual d q 22+thirdResidualOn r K 22)=_
  rw [mul_add,←mul_assoc,mul_comm (r+1) 2,mul_assoc,real_central_row_22 d spec q,third_residual_row_22 r (ratio_units spec).1 (ratio_units spec).2]
  dsimp only [K,q,r]
  simp only [mixedK56 d spec t, mixedK58 d spec t, mixedK60 d spec t]
  simp only [tau_velocity_table]
  dsimp [kernelVelocity,expandedPolar,tauVelocityTable]
  have same : ratio d=r := rfl
  try simp only [same]
  obtain ⟨nr,ng⟩:=ratio_units spec
  have relation : r*(d 1-d 2)-(d 0-d 1)=0 := by dsimp [r,ratio]; rw [div_mul_cancel₀ _ spec.gap12,sub_self]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(2 * (t 0) * (t 1) * (r + 1) * (((d 0) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹) - ((d 0) * (((d 1) - (d 2)))⁻¹ * ((r + 1))⁻¹) - ((d 1) * (((d 1) - (d 2)))⁻¹ * (r)⁻¹) + ((d 2) * (((d 1) - (d 2)))⁻¹ * ((r + 1))⁻¹) + (2 * ((r + 1))⁻¹ * r) + (2 * ((r + 1))⁻¹) - 2)), (-((t 1) * ((r + 1) ^ 2) * ((-(r * (t 1))) + (2 * (t 0))) * (((d 0) * (r)⁻¹) - ((d 1) * (r)⁻¹) - (d 1) + (d 2))))]
  trans scalarHorner (((d 0) - (d 2)))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.gap02
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-((t 1) * (r + 1) * ((-((d 0) * (r)⁻¹ * (t 1) * (r ^ 2))) + (2 * (d 0) * (r)⁻¹ * r * (t 0)) - ((d 0) * (r)⁻¹ * r * (t 1)) + (2 * (d 0) * (r)⁻¹ * (t 0)) - (4 * (d 0) * ((r + 1))⁻¹ * r * (t 0)) - (4 * (d 0) * ((r + 1))⁻¹ * (t 0)) + (4 * (d 0) * (t 0)) + ((d 1) * (r)⁻¹ * (t 1) * (r ^ 2)) - (2 * (d 1) * (r)⁻¹ * r * (t 0)) + ((d 1) * (r)⁻¹ * r * (t 1)) - (2 * (d 1) * (r)⁻¹ * (t 0)) + ((d 1) * (t 1) * (r ^ 2)) - (2 * (d 1) * r * (t 0)) + ((d 1) * r * (t 1)) - (2 * (d 1) * (t 0)) + (4 * (d 2) * ((r + 1))⁻¹ * r * (t 0)) + (4 * (d 2) * ((r + 1))⁻¹ * (t 0)) - ((d 2) * (t 1) * (r ^ 2)) + (2 * (d 2) * r * (t 0)) - ((d 2) * r * (t 1)) - (2 * (d 2) * (t 0))))), (2 * (t 0) * (t 1) * (r + 1) * ((d 0) - (d 2)) * (((d 0) * (r)⁻¹) - ((d 0) * ((r + 1))⁻¹) - ((d 1) * (r)⁻¹) + ((d 2) * ((r + 1))⁻¹)))]
  trans scalarHorner (((d 1) - (d 2)))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.gap12
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  let cs2 : List ℝ := [(-((t 1) * (r + 1) * ((2 * ((r + 1))⁻¹ * (t 0) * ((d 0) ^ 2)) - (4 * (d 0) * (d 1) * ((r + 1))⁻¹ * r * (t 0)) - (4 * (d 0) * (d 1) * ((r + 1))⁻¹ * (t 0)) + (4 * (d 0) * (d 1) * (t 0)) + (4 * (d 0) * (d 2) * ((r + 1))⁻¹ * r * (t 0)) - (4 * (d 0) * (d 2) * (t 0)) + ((t 1) * ((d 1) ^ 2) * (r ^ 2)) - (2 * r * (t 0) * ((d 1) ^ 2)) + (r * (t 1) * ((d 1) ^ 2)) - (2 * (t 0) * ((d 1) ^ 2)) + (4 * (d 1) * (d 2) * ((r + 1))⁻¹ * r * (t 0)) + (4 * (d 1) * (d 2) * ((r + 1))⁻¹ * (t 0)) - (2 * (d 1) * (d 2) * (t 1) * (r ^ 2)) + (4 * (d 1) * (d 2) * r * (t 0)) - (2 * (d 1) * (d 2) * r * (t 1)) - (4 * ((r + 1))⁻¹ * r * (t 0) * ((d 2) ^ 2)) - (2 * ((r + 1))⁻¹ * (t 0) * ((d 2) ^ 2)) + ((t 1) * ((d 2) ^ 2) * (r ^ 2)) - (2 * r * (t 0) * ((d 2) ^ 2)) + (r * (t 1) * ((d 2) ^ 2)) + (2 * (t 0) * ((d 2) ^ 2))))), ((t 1) * (r + 1) * ((d 0) - (d 1)) * ((2 * (d 0) * (t 0)) + ((d 1) * (t 1) * (r ^ 2)) - (2 * (d 1) * r * (t 0)) + ((d 1) * r * (t 1)) - (2 * (d 1) * (t 0)) - ((d 2) * (t 1) * (r ^ 2)) + (2 * (d 2) * r * (t 0)) - ((d 2) * r * (t 1))))]
  trans scalarHorner (r)⁻¹ cs2
  · dsimp [cs2,scalarHorner]; ring
  apply scalar_horner_zero nr
  dsimp only [cs2,clearedHorner,List.length_cons,List.length_nil]
  let cs3 : List ℝ := [((t 1) * (r + 1) * ((2 * (t 0) * ((d 0) ^ 2)) + ((d 0) * (d 1) * (t 1) * (r ^ 2)) - (6 * (d 0) * (d 1) * r * (t 0)) + ((d 0) * (d 1) * r * (t 1)) - (4 * (d 0) * (d 1) * (t 0)) - ((d 0) * (d 2) * (t 1) * (r ^ 2)) + (6 * (d 0) * (d 2) * r * (t 0)) - ((d 0) * (d 2) * r * (t 1)) - ((t 1) * ((d 1) ^ 2) * (r ^ 3)) + (2 * (t 0) * ((d 1) ^ 2) * (r ^ 2)) - (2 * (t 1) * ((d 1) ^ 2) * (r ^ 2)) + (4 * r * (t 0) * ((d 1) ^ 2)) - (r * (t 1) * ((d 1) ^ 2)) + (2 * (t 0) * ((d 1) ^ 2)) + (2 * (d 1) * (d 2) * (t 1) * (r ^ 3)) - (4 * (d 1) * (d 2) * (t 0) * (r ^ 2)) + (3 * (d 1) * (d 2) * (t 1) * (r ^ 2)) - (2 * (d 1) * (d 2) * r * (t 0)) + ((d 1) * (d 2) * r * (t 1)) - ((t 1) * ((d 2) ^ 2) * (r ^ 3)) + (2 * (t 0) * ((d 2) ^ 2) * (r ^ 2)) - ((t 1) * ((d 2) ^ 2) * (r ^ 2)) - (2 * r * (t 0) * ((d 2) ^ 2)))), (-(2 * r * (t 0) * (t 1) * (r + 1) * ((d 0) - (d 2)) * ((d 0) - (2 * (d 1) * r) - (2 * (d 1)) + (2 * (d 2) * r) + (d 2))))]
  trans scalarHorner ((r + 1))⁻¹ cs3
  · dsimp [cs3,scalarHorner]; ring
  apply scalar_horner_zero ng
  dsimp only [cs3,clearedHorner,List.length_cons,List.length_nil]
  linear_combination ((-((t 1) * (r + 1) * ((2 * (d 0) * (t 0)) + ((d 1) * (t 1) * (r ^ 3)) - (2 * (d 1) * (t 0) * (r ^ 2)) + (2 * (d 1) * (t 1) * (r ^ 2)) - (4 * (d 1) * r * (t 0)) + ((d 1) * r * (t 1)) - (2 * (d 1) * (t 0)) - ((d 2) * (t 1) * (r ^ 3)) + (2 * (d 2) * (t 0) * (r ^ 2)) - (2 * (d 2) * (t 1) * (r ^ 2)) + (4 * (d 2) * r * (t 0)) - ((d 2) * r * (t 1)))))) * relation

end
end Ericksen.Plane
