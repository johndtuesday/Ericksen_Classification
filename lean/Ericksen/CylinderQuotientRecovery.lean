import Ericksen.CylinderPhysicalVariations
import Ericksen.CylinderTangentDerivations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Topology Filter Matrix Local

/-- Physical cylindrical derivative of (R, κ(θ+φ), Z) in the two orthonormal rulers. -/
def quotientJac (κ r R Rr Rz φr φz Zr Zz : ℝ) : Mat :=
  !![Rr,0,Rz; κ*R*φr,κ*R/r,κ*R*φz; Zr,0,Zz]

/-- Target radius in source coordinates, recovered from the angular diagonal at positive winding. -/
def targetRadius (κ r : ℝ) (C : Mat) := r*Real.sqrt (C 1 1)/κ

/-- Phase covector in source-angle units. The horizontal Cartesian indices are 0 and 2. -/
def phaseEntry (r : ℝ) (C : Mat) (i : Fin 3) := C i 1/(r*C 1 1)

/-- Horizontal metric after subtracting the angular contribution. -/
def horizontalEntry (C : Mat) (i j : Fin 3) := C i j-C i 1*C j 1/C 1 1

/-- Recovered axial height derivative in the oriented branch of the square root. -/
def heightZ (C : Mat) (Rz : ℝ) := Real.sqrt (horizontalEntry C 2 2-Rz^2)

/-- Recovered radial height derivative after the height orientation has been chosen. -/
def heightR (C : Mat) (Rr Rz : ℝ) := (horizontalEntry C 0 2-Rr*Rz)/heightZ C Rz

/-- On the physical quotient Jacobian the angular diagonal, both phase entries,
and all three horizontal metric entries are recovered exactly. -/
theorem quotient_gram_recovery {κ r R : ℝ} (pk : 0<κ) (pr : 0<r) (pR : 0<R)
    (Rr Rz φr φz Zr Zz : ℝ) :
    let J := quotientJac κ r R Rr Rz φr φz Zr Zz
    let C := J.transpose*J
    targetRadius κ r C=R ∧ phaseEntry r C 0=φr ∧ phaseEntry r C 2=φz ∧
      horizontalEntry C 0 0=Rr^2+Zr^2 ∧ horizontalEntry C 0 2=Rr*Rz+Zr*Zz ∧
      horizontalEntry C 2 2=Rz^2+Zz^2 := by
  intro J C
  have ang : C 1 1=(κ*R/r)^2 := by simp [C,J,quotientJac,mul_apply,Fin.sum_univ_three]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [targetRadius,ang,Real.sqrt_sq (by positivity)]
    field_simp
  all_goals simp [phaseEntry,horizontalEntry,C,J,quotientJac,mul_apply,Fin.sum_univ_three]
  all_goals field_simp [pk.ne',pr.ne',pR.ne']; ring

/-- The two height derivatives are recovered, with the precise positive
height derivative required to choose the square-root branch. -/
theorem quotient_height_recovery {κ r R Zz : ℝ} (pk : 0<κ) (pr : 0<r) (pR : 0<R)
    (pz : 0<Zz) (Rr Rz φr φz Zr : ℝ) :
    let J := quotientJac κ r R Rr Rz φr φz Zr Zz
    let C := J.transpose*J
    heightZ C Rz=Zz ∧ heightR C Rr Rz=Zr := by
  intro J C
  obtain ⟨_,_,_,_,rz,zz⟩ := quotient_gram_recovery pk pr pR Rr Rz φr φz Zr Zz
  have z : heightZ C Rz=Zz := by unfold heightZ; rw [zz]; simp [Real.sqrt_sq pz.le]
  refine ⟨z,?_⟩
  unfold heightR; rw [z,rz]; field_simp [pz.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive square-root germ for analytic data in any real normed parameter space. -/
theorem positive_sqrt_analytic {f : E → ℝ} {x : E} (a : AnalyticAt ℝ f x) (p : 0<f x) :
    AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
  have h := analyticAt_rexp.comp (((analyticAt_log p).comp a).mul (analyticAt_const (v:=(1/2:ℝ))))
  apply h.congr
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds p)] with y hy
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]; rfl

/-- Analytic decoding from a measured tensor family near a positive-radius mixed
cylinder. Both square roots are controlled at the mark. -/
theorem quotient_recovery_analytic (κ : ℝ) (r : E → ℝ) (C : E → Mat) (Rr Rz : E → ℝ) {x : E}
    (ar : AnalyticAt ℝ r x) (ac : ∀ i j,AnalyticAt ℝ (fun y => C y i j) x)
    (arr : AnalyticAt ℝ Rr x) (arz : AnalyticAt ℝ Rz x)
    (pr : 0<r x) (ang : 0<C x 1 1) (zpos : 0<horizontalEntry (C x) 2 2-(Rz x)^2) :
    AnalyticAt ℝ (fun y => targetRadius κ (r y) (C y)) x ∧
    (∀ i,AnalyticAt ℝ (fun y => phaseEntry (r y) (C y) i) x) ∧
    (∀ i j,AnalyticAt ℝ (fun y => horizontalEntry (C y) i j) x) ∧
    AnalyticAt ℝ (fun y => heightZ (C y) (Rz y)) x ∧
    AnalyticAt ℝ (fun y => heightR (C y) (Rr y) (Rz y)) x := by
  have h (i j : Fin 3) : AnalyticAt ℝ (fun y => horizontalEntry (C y) i j) x :=
    (ac i j).sub (((ac i 1).mul (ac j 1)).div (ac 1 1) ang.ne')
  have z := positive_sqrt_analytic ((h 2 2).sub (arz.pow 2)) zpos
  refine ⟨?_,fun i => (ac i 1).div (ar.mul (ac 1 1)) (mul_pos pr ang).ne',h,z,?_⟩
  · simpa [targetRadius,div_eq_mul_inv] using (ar.mul (positive_sqrt_analytic (ac 1 1) ang)).mul
      (analyticAt_const (v:=κ⁻¹))
  · exact ((h 0 2).sub (arr.mul arz)).div z (Real.sqrt_pos.mpr zpos).ne'

end
end Ericksen.Plane.CylinderModes
