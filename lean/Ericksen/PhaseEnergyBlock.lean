import Ericksen.SharpRotationMobilities

namespace Ericksen.Plane.Meridian
open Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- In the physical polar block the angular coupling measures the
horizontal phase; the angular cofactor measures the adjugate meridian
energy. Signed unit volume removes the constant term of the latter. -/
theorem orbit_block_energy_readings (a b c e p t m k : ℝ)
    (vol : (a*e-b*c)*k=1) :
    let L : Mat := !![a,0,b;m*p,k,m*t;c,0,e]
    let C := L.transpose*L
    (C*C) 1 1-(C 1 1)^2=(k*m)^2*(p^2+t^2) ∧
    C 1 1*C.adjugate 1 1-1=(k*m)^2*((a*t-b*p)^2+(c*t-e*p)^2) := by
  dsimp only
  have square : ((a*e-b*c)*k)^2=1 := by rw [vol]; norm_num
  constructor <;>
    simp [adjugate_fin_three,mul_apply,transpose_apply,Fin.sum_univ_three,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · ring
  · linear_combination square

/-- Actual D/r² and E/r² tested on the phase gradient have a common
scalar calibration and give the two meridian energies. -/
theorem quotient_phase_forms (R Z ψ : P → ℝ) (y : P) (v : ℝ) :
    let g : P := fun i => partial₂ i ψ y
    let α := v^2*(R y)^2/(y 0)^2
    let A := scalarQuotientMobility (fun z : P => v^2*(R z)^2/(z 0)^2)
    quotientForm A y g=α*((g 0)^2+(g 1)^2) ∧
    quotientForm (inverseRotationMobility R Z v) y g=α*((partial₂ 0 R y*g 1-partial₂ 1 R y*g 0)^2+
      (partial₂ 0 Z y*g 1-partial₂ 1 Z y*g 0)^2) := by
  simp [quotientForm,scalarQuotientMobility,inverseRotationMobility,meridianGram,adjugate_fin_two,Fin.sum_univ_two]
  constructor <;> ring

end
end Ericksen.Plane.Meridian
