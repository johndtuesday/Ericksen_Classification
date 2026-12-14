import Ericksen.InverseKillingFlux

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- The pullback of the target meridional metric in the two physical source coordinates. -/
def meridianGram (R Z : P → ℝ) (y : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => partial₂ i R y * partial₂ j R y + partial₂ i Z y * partial₂ j Z y

/-- Normalized inverse mobility E/r² of §H.6.1. -/
def inverseRotationMobility (R Z : P → ℝ) (v : ℝ) (y : P) (i j : Fin 2) : ℝ :=
  (v^2*(R y)^2/(y 0)^2)*(meridianGram R Z y).adjugate i j

/-- The middle component of the polar Piola current; it depends only on r,z. -/
def inverseAngleDensity (R Z ψ : P → ℝ) (w v : ℝ) (y : P) :=
  let a := partial₂ 0 R y; let b := partial₂ 1 R y
  let c := partial₂ 0 Z y; let d := partial₂ 1 Z y
  let p := partial₂ 0 ψ y; let t := partial₂ 1 ψ y
  w*y 0*((a*d-b*c)^2+(R y*v)^2*((a*t-b*p)^2+(c*t-d*p)^2))

def inverseAngularFlux (R Z ψ : P → ℝ) (w v : ℝ) (q : V) : V :=
  let y := radiusHeight q
  let flow := quotientFlux (inverseRotationMobility R Z v) ψ
  ![-((y 0)^3*flow 0 y),inverseAngleDensity R Z ψ w v y,-((y 0)^3*flow 1 y)]

/-- Gradient between the source and target cylindrical orthonormal frames. -/
def unitMeridianGradient (R Z ψ : P → ℝ) (κ v : ℝ) (y : P) : Mat :=
  !![partial₂ 0 R y,0,partial₂ 1 R y; (R y*v)*partial₂ 0 ψ y,R y*κ/y 0,(R y*v)*partial₂ 1 ψ y;
    partial₂ 0 Z y,0,partial₂ 1 Z y]

theorem quotient_unit_gradient {R Z ψ : P → ℝ} {p : V} (κ v : ℝ)
    (rr : DifferentiableAt ℝ R (radiusHeight p)) (rz : DifferentiableAt ℝ Z (radiusHeight p))
    (rp : DifferentiableAt ℝ ψ (radiusHeight p)) :
    jac (quotientPlacement R Z ψ κ v) p*F3.scaleColumns (p 0)⁻¹=
    F3.rotation (κ*p 1+v*ψ (radiusHeight p))*unitMeridianGradient R Z ψ κ v (radiusHeight p) := by
  rw [quotient_placement_jac κ v rr rz rp,Matrix.mul_assoc]
  apply congrArg (fun A : Mat => F3.rotation _*A)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitMeridianGradient,F3.scaleColumns,div_eq_mul_inv,mul_apply,
    Fin.sum_univ_three,mul_assoc,show radiusHeight p 0=p 0 from rfl]

/-- The angular column of the adjugate of a sheared meridional Gram,
including its radial and axial signs. No division or eigenvalue ordering enters. -/
theorem adjugate_angular_column (a b c d p t m k s : ℝ) :
    let L : Mat := !![a,0,b;m*p,k,m*t;c,0,d]
    (L.transpose*L).adjugate.mulVec ![0,s,0] =
      ![-s*k*m*((b^2+d^2)*p-(a*b+c*d)*t),
        s*((a*d-b*c)^2+m^2*((a*t-b*p)^2+(c*t-d*p)^2)),
        -s*k*m*((a^2+c^2)*t-(a*b+c*d)*p)] := by
  ext i
  fin_cases i <;> simp [adjugate_fin_three,mulVec,dotProduct,mul_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

/-- Piola transformation of the material adjugate metric, evaluated at the
actual Cartesian derivative of the placement near one regular parameter. -/
theorem piola_inverse_angular_at {f : V → V} {R Z ψ : P → ℝ} {p : V} {w v : ℝ}
    (hr : 0<p 0) (hw : w≠0) (df : DifferentiableAt ℝ f (F3.source p))
    (rr : DifferentiableAt ℝ R (radiusHeight p)) (rz : DifferentiableAt ℝ Z (radiusHeight p))
    (rp : DifferentiableAt ℝ ψ (radiusHeight p))
    (agree : f ∘ F3.source =ᶠ[𝓝 p] quotientPlacement R Z ψ (v/w) v) :
    piolaFlux F3.source (killingFlux (fun x => (pullMetric f x).adjugate) (axisRotation w)) p =
      inverseAngularFlux R Z ψ w v p := by
  let y := radiusHeight p
  let E := F3.rotation (p 1)
  let A := quotientPlacement R Z ψ (v/w) v
  let m := R y*v
  let k := R y*(v/w)/p 0
  let L := unitMeridianGradient R Z ψ (v/w) v y
  have G : cylindricalGram A p=L.transpose*L := by
    dsimp only [cylindricalGram]
    rw [show jac A p*F3.scaleColumns (p 0)⁻¹=_ from quotient_unit_gradient (v/w) v rr rz rp,
      transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  have C : pullMetric f (F3.source p)=BlockStress.conjugate E (L.transpose*L) := by
    rw [pullMetric,chartJac_eq df,cartesian_gram_of_polar_germ hr df agree]
    simp only [rotatedCylinderTensor,F3.source,cylinder_axes_at_polar hr]
    rw [show cylindricalGram (quotientPlacement R Z ψ (v/w) v) p=_ from G]; rfl
  have field : (axisRotation w).field (F3.source p)=E.mulVec ![0,w*p 0,0] := by
    rw [axis_rotation_field]; ext i
    fin_cases i <;> simp [E,F3.rotation,F3.source,cyl,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  have axes : (chartJac F3.source p).adjugate*E=!![p 0,0,0;0,1,0;0,0,p 0] := by
    rw [chartJac_eq ((F3.source_smooth p).differentiableAt le_rfl),F3.source_jac,adjugate_mul_distrib,
      Matrix.mul_assoc,show (F3.rotation (p 1)).adjugate*E=_ from adjugate_mul _,F3.rotation_det,one_smul,mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,adjugate_fin_three]
  have cancel : E.transpose.mulVec (E.mulVec ![0,w*p 0,0])=![0,w*p 0,0] := by
    rw [mulVec_mulVec,show E.transpose*E=1 from F3.rotation_transpose_mul _,one_mulVec]
  change (chartJac F3.source p).adjugate.mulVec ((pullMetric f (F3.source p)).adjugate.mulVec _) = _
  rw [C,BlockStress.adjugate_conj E _ (F3.rotation_transpose_mul _),field]
  simp only [BlockStress.conjugate,←mulVec_mulVec]
  rw [cancel,mulVec_mulVec _ _ E,axes]
  have col := adjugate_angular_column (partial₂ 0 R y) (partial₂ 1 R y) (partial₂ 0 Z y)
    (partial₂ 1 Z y) (partial₂ 0 ψ y) (partial₂ 1 ψ y) m k (w*p 0)
  change (L.transpose*L).adjugate.mulVec _=_ at col
  rw [col]
  ext i
  fin_cases i <;> simp [inverseAngularFlux,inverseAngleDensity,inverseRotationMobility,quotientFlux,
    meridianGram,adjugate_fin_two,mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two,
    m,k,y,partial₂,show radiusHeight p 0=p 0 from rfl] <;> field_simp [hr.ne',hw] <;> ring

end
end Ericksen.Plane.Meridian
