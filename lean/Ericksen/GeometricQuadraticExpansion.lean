import Ericksen.PolarizedFrameRows
import Ericksen.SpectralDenominators

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- The ordered Jacobi, curvature and curl quadrics in expanded form. -/
def expandedGeometry {A : Type*} [CommRing A] [Algebra ℝ A] (d : V) (x : Fin 9 → A) (s : Fin 21) : A :=
  match s.val with
  | 0 => ((-1) : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 6) + ((-1) : ℝ) • (x 3 * x 8) + (1 : ℝ) • (x 5 * x 6)
  | 1 => (1 : ℝ) • (x 0 * x 4) + ((-1) : ℝ) • (x 1 * x 3) + ((-1) : ℝ) • (x 4 * x 8) + (1 : ℝ) • (x 5 * x 7)
  | 2 => (1 : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 1 * x 8) + ((-1) : ℝ) • (x 2 * x 3) + ((-1) : ℝ) • (x 2 * x 7)
  | 3 => (1 : ℝ) • (x 0 * x 0) + (1 : ℝ) • (x 1 * x 1) + (3/4 : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 7) + ((-1/4) : ℝ) • (x 4 * x 4) + ((-1/2) : ℝ) • (x 4 * x 6) + ((-1/4) : ℝ) • (x 6 * x 6)
  | 4 => ((-1) : ℝ) • (x 0 * x 8) + ((-1/4) : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + (1/2 : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 3) + (3/4 : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (1 : ℝ) • (x 5 * x 5) + ((-1/4) : ℝ) • (x 6 * x 6)
  | 5 => (1 : ℝ) • (x 1 * x 5) + ((-1/4) : ℝ) • (x 2 * x 2) + ((-1/2) : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + ((-1/4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (3/4 : ℝ) • (x 6 * x 6) + (1 : ℝ) • (x 7 * x 7) + (1 : ℝ) • (x 8 * x 8)
  | 6 => (1 : ℝ) • (x 0 * x 3) + ((-1) : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 4) + (1 : ℝ) • (x 1 * x 6) + (1 : ℝ) • (x 2 * x 5)
  | 7 => (1 : ℝ) • (x 0 * x 4) + (1 : ℝ) • (x 0 * x 6) + ((-1) : ℝ) • (x 1 * x 3) + (1 : ℝ) • (x 1 * x 7) + (1 : ℝ) • (x 2 * x 8)
  | 8 => ((-1) : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 2 * x 3) + ((-1) : ℝ) • (x 3 * x 6) + ((-1) : ℝ) • (x 4 * x 7) + ((-1) : ℝ) • (x 5 * x 8)
  | 9 => (1 : ℝ) • (x 0 * x 0) + (((d 1) * ((d 0))⁻¹) : ℝ) • (x 1 * x 1) + (((3 * (d 2) * ((d 0))⁻¹) / 4) : ℝ) • (x 2 * x 2) + ((((d 1) * ((d 0))⁻¹) / 2) : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + (((d 1) * ((d 2))⁻¹) : ℝ) • (x 3 * x 7) + (((-(((d 0))⁻¹ * ((d 2))⁻¹ * ((d 1) ^ 2))) / 4) : ℝ) • (x 4 * x 4) + (((-((d 1) * ((d 2))⁻¹)) / 2) : ℝ) • (x 4 * x 6) + (((-((d 0) * ((d 2))⁻¹)) / 4) : ℝ) • (x 6 * x 6)
  | 10 => ((-((d 2) * ((d 1))⁻¹)) : ℝ) • (x 0 * x 8) + (((-(((d 0))⁻¹ * ((d 1))⁻¹ * ((d 2) ^ 2))) / 4) : ℝ) • (x 2 * x 2) + ((((d 2) * ((d 0))⁻¹) / 2) : ℝ) • (x 2 * x 4) + ((((d 2) * ((d 1))⁻¹) / 2) : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 3) + (((3 * (d 1) * ((d 0))⁻¹) / 4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (((d 2) * ((d 0))⁻¹) : ℝ) • (x 5 * x 5) + (((-((d 0) * ((d 1))⁻¹)) / 4) : ℝ) • (x 6 * x 6)
  | 11 => (((d 2) * ((d 0))⁻¹) : ℝ) • (x 1 * x 5) + (((-(((d 0))⁻¹ * ((d 1))⁻¹ * ((d 2) ^ 2))) / 4) : ℝ) • (x 2 * x 2) + (((-((d 2) * ((d 0))⁻¹)) / 2) : ℝ) • (x 2 * x 4) + (((-((d 2) * ((d 1))⁻¹)) / 2) : ℝ) • (x 2 * x 6) + (((-((d 1) * ((d 0))⁻¹)) / 4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (((3 * (d 0) * ((d 1))⁻¹) / 4) : ℝ) • (x 6 * x 6) + (1 : ℝ) • (x 7 * x 7) + (((d 2) * ((d 1))⁻¹) : ℝ) • (x 8 * x 8)
  | 12 => (1 : ℝ) • (x 0 * x 3) + ((-1) : ℝ) • (x 0 * x 7) + (((d 1) * ((d 0))⁻¹) : ℝ) • (x 1 * x 4) + (1 : ℝ) • (x 1 * x 6) + (((d 2) * ((d 0))⁻¹) : ℝ) • (x 2 * x 5)
  | 13 => (1 : ℝ) • (x 0 * x 4) + (((d 0) * ((d 1))⁻¹) : ℝ) • (x 0 * x 6) + ((-1) : ℝ) • (x 1 * x 3) + (1 : ℝ) • (x 1 * x 7) + (((d 2) * ((d 1))⁻¹) : ℝ) • (x 2 * x 8)
  | 14 => ((-1) : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 2 * x 3) + ((-((d 0) * ((d 2))⁻¹)) : ℝ) • (x 3 * x 6) + ((-((d 1) * ((d 2))⁻¹)) : ℝ) • (x 4 * x 7) + ((-1) : ℝ) • (x 5 * x 8)
  | 15 => ((-2) : ℝ) • (x 0 * x 1) + ((-1) : ℝ) • (x 0 * x 5) + ((-1) : ℝ) • (x 2 * x 3)
  | 16 => ((-1) : ℝ) • (x 0 * x 4) + ((-1) : ℝ) • (x 1 * x 3) + ((-2) : ℝ) • (x 3 * x 5)
  | 17 => ((-1) : ℝ) • (x 0 * x 7) + ((-1) : ℝ) • (x 1 * x 6) + ((-1) : ℝ) • (x 3 * x 8) + ((-1) : ℝ) • (x 5 * x 6)
  | 18 => (2 : ℝ) • (x 0 * x 1) + ((-1) : ℝ) • (x 1 * x 8) + ((-1) : ℝ) • (x 2 * x 7)
  | 19 => (1 : ℝ) • (x 0 * x 4) + (1 : ℝ) • (x 1 * x 3) + ((-1) : ℝ) • (x 4 * x 8) + ((-1) : ℝ) • (x 5 * x 7)
  | 20 => (1 : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 6) + ((-2) : ℝ) • (x 7 * x 8)
  | _ => 0

private theorem realGeometry0 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 0=expandedGeometry d x 0 := by
  change -(∑ m : Fin 3,(Frame.coeff x 1 2 m*Frame.coeff x 0 m 0+Frame.coeff x 2 0 m*Frame.coeff x 1 m 0+Frame.coeff x 0 1 m*Frame.coeff x 2 m 0))=_
  rw [Fin.sum_univ_three]
  change  -((((x 6) * (0:ℝ)) + ((-x 3) * (-x 0)) + ((x 0) * (-x 3))) + (((x 7) * (x 0)) + ((-x 4) * (0:ℝ)) + ((x 1) * (-x 6))) + (((x 8) * (x 3)) + ((-x 5) * (x 6)) + ((x 2) * (0:ℝ))))=((-1) : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 6) + ((-1) : ℝ) • (x 3 * x 8) + (1 : ℝ) • (x 5 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry1 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 1=expandedGeometry d x 1 := by
  change -(∑ m : Fin 3,(Frame.coeff x 1 2 m*Frame.coeff x 0 m 1+Frame.coeff x 2 0 m*Frame.coeff x 1 m 1+Frame.coeff x 0 1 m*Frame.coeff x 2 m 1))=_
  rw [Fin.sum_univ_three]
  change  -((((x 6) * (0:ℝ)) + ((-x 3) * (-x 1)) + ((x 0) * (-x 4))) + (((x 7) * (x 1)) + ((-x 4) * (0:ℝ)) + ((x 1) * (-x 7))) + (((x 8) * (x 4)) + ((-x 5) * (x 7)) + ((x 2) * (0:ℝ))))=(1 : ℝ) • (x 0 * x 4) + ((-1) : ℝ) • (x 1 * x 3) + ((-1) : ℝ) • (x 4 * x 8) + (1 : ℝ) • (x 5 * x 7)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry2 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 2=expandedGeometry d x 2 := by
  change -(∑ m : Fin 3,(Frame.coeff x 1 2 m*Frame.coeff x 0 m 2+Frame.coeff x 2 0 m*Frame.coeff x 1 m 2+Frame.coeff x 0 1 m*Frame.coeff x 2 m 2))=_
  rw [Fin.sum_univ_three]
  change  -((((x 6) * (0:ℝ)) + ((-x 3) * (-x 2)) + ((x 0) * (-x 5))) + (((x 7) * (x 2)) + ((-x 4) * (0:ℝ)) + ((x 1) * (-x 8))) + (((x 8) * (x 5)) + ((-x 5) * (x 8)) + ((x 2) * (0:ℝ))))=(1 : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 1 * x 8) + ((-1) : ℝ) • (x 2 * x 3) + ((-1) : ℝ) • (x 2 * x 7)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry3 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 3=expandedGeometry d x 3 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 1 1 m*gamma (fun _ => 1) x 0 m 0-gamma (fun _ => 1) x 0 1 m*gamma (fun _ => 1) x 1 m 0-Frame.coeff x 0 1 m*gamma (fun _ => 1) x m 1 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 1)+(1:ℝ)*(x 1))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 0)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(x 0)))) - ((x 0) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 1)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 1))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 1)+(1:ℝ)*(x 1)))) - ((x 1) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 1)+(1:ℝ)*(x 1))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(x 7)+(1:ℝ)*(-x 7))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 2)-(1:ℝ)*(x 6)+(1:ℝ)*(-x 4))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2)))) - ((x 2) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 6)-(1:ℝ)*(-x 2)+(1:ℝ)*(x 4))))))=(1 : ℝ) • (x 0 * x 0) + (1 : ℝ) • (x 1 * x 1) + (3/4 : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 7) + ((-1/4) : ℝ) • (x 4 * x 4) + ((-1/2) : ℝ) • (x 4 * x 6) + ((-1/4) : ℝ) • (x 6 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry4 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 4=expandedGeometry d x 4 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 2 2 m*gamma (fun _ => 1) x 0 m 0-gamma (fun _ => 1) x 0 2 m*gamma (fun _ => 1) x 2 m 0-Frame.coeff x 0 2 m*gamma (fun _ => 1) x m 2 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 5)+(1:ℝ)*(x 5))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 3)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(x 3)))) - ((x 3) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 8)+(1:ℝ)*(x 8))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 6)-(1:ℝ)*(-x 2)+(1:ℝ)*(x 4)))) - ((x 4) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 5)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 5))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 5)+(1:ℝ)*(x 5)))) - ((x 5) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 5)+(1:ℝ)*(x 5))))))=((-1) : ℝ) • (x 0 * x 8) + ((-1/4) : ℝ) • (x 2 * x 2) + (1/2 : ℝ) • (x 2 * x 4) + (1/2 : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 3) + (3/4 : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (1 : ℝ) • (x 5 * x 5) + ((-1/4) : ℝ) • (x 6 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry5 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 5=expandedGeometry d x 5 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 2 2 m*gamma (fun _ => 1) x 1 m 1-gamma (fun _ => 1) x 1 2 m*gamma (fun _ => 1) x 2 m 1-Frame.coeff x 1 2 m*gamma (fun _ => 1) x m 2 1))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 5)+(1:ℝ)*(x 5))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 1)-(1:ℝ)*(x 1)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 4)-(1:ℝ)*(x 2)+(1:ℝ)*(x 6)))) - ((x 6) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 8)+(1:ℝ)*(x 8))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 7)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(x 7)))) - ((x 7) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 8)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 8))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 8)+(1:ℝ)*(x 8)))) - ((x 8) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 8)+(1:ℝ)*(x 8))))))=(1 : ℝ) • (x 1 * x 5) + ((-1/4) : ℝ) • (x 2 * x 2) + ((-1/2) : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + ((-1/4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (3/4 : ℝ) • (x 6 * x 6) + (1 : ℝ) • (x 7 * x 7) + (1 : ℝ) • (x 8 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry6 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 6=expandedGeometry d x 6 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 1 2 m*gamma (fun _ => 1) x 0 m 0-gamma (fun _ => 1) x 0 2 m*gamma (fun _ => 1) x 1 m 0-Frame.coeff x 0 1 m*gamma (fun _ => 1) x m 2 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 0)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(x 0)))) - ((x 0) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 1)+(1:ℝ)*(x 1)))) - ((x 1) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 8)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 8))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 5)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 5))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2)))) - ((x 2) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 5)+(1:ℝ)*(x 5))))))=(1 : ℝ) • (x 0 * x 3) + ((-1) : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 4) + (1 : ℝ) • (x 1 * x 6) + (1 : ℝ) • (x 2 * x 5)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry7 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 7=expandedGeometry d x 7 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 1 2 m*gamma (fun _ => 1) x 0 m 1-gamma (fun _ => 1) x 0 2 m*gamma (fun _ => 1) x 1 m 1-Frame.coeff x 0 1 m*gamma (fun _ => 1) x m 2 1))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 6)-(1:ℝ)*(-x 4)+(1:ℝ)*(x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(x 0)+(1:ℝ)*(-x 0)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 3)-(1:ℝ)*(-x 3)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 1)-(1:ℝ)*(x 1)+(1:ℝ)*(0:ℝ)))) - ((x 0) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 1)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 1)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - ((x 1) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(x 8)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 8))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 4)-(1:ℝ)*(-x 6)+(1:ℝ)*(-x 2)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 5)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 5))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 7)-(1:ℝ)*(-x 7)+(1:ℝ)*(0:ℝ)))) - ((x 2) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(-x 8)+(1:ℝ)*(x 8))))))=(1 : ℝ) • (x 0 * x 4) + (1 : ℝ) • (x 0 * x 6) + ((-1) : ℝ) • (x 1 * x 3) + (1 : ℝ) • (x 1 * x 7) + (1 : ℝ) • (x 2 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry8 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 8=expandedGeometry d x 8 := by
  change -(∑ m : Fin 3,(gamma (fun _ => 1) x 2 1 m*gamma (fun _ => 1) x 0 m 2-gamma (fun _ => 1) x 0 1 m*gamma (fun _ => 1) x 2 m 2-Frame.coeff x 0 2 m*gamma (fun _ => 1) x m 1 2))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 6)-(1:ℝ)*(-x 2)+(1:ℝ)*(x 4))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(x 3)+(1:ℝ)*(-x 3)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 0)-(1:ℝ)*(-x 0)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 5)-(1:ℝ)*(x 5)+(1:ℝ)*(0:ℝ)))) - ((x 3) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 2)-(1:ℝ)*(x 6)+(1:ℝ)*(-x 4))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 7)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(x 7))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 2)-(1:ℝ)*(x 6)+(1:ℝ)*(-x 4)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 1)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 1))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 8)-(1:ℝ)*(x 8)+(1:ℝ)*(0:ℝ)))) - ((x 4) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(x 7)+(1:ℝ)*(-x 7))))) + ((((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 8)-(1:ℝ)*(x 8)+(1:ℝ)*(0:ℝ))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(x 5)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(-x 5)))) - (((2*(1:ℝ))⁻¹*((1:ℝ)*(x 2)-(1:ℝ)*(x 6)+(1:ℝ)*(-x 4))) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(0:ℝ)-(1:ℝ)*(0:ℝ)+(1:ℝ)*(0:ℝ)))) - ((x 5) * ((2*(1:ℝ))⁻¹*((1:ℝ)*(-x 8)-(1:ℝ)*(x 8)+(1:ℝ)*(0:ℝ))))))=((-1) : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 2 * x 3) + ((-1) : ℝ) • (x 3 * x 6) + ((-1) : ℝ) • (x 4 * x 7) + ((-1) : ℝ) • (x 5 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry9 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 9=expandedGeometry d x 9 := by
  change -(∑ m : Fin 3,(gamma d x 1 1 m*gamma d x 0 m 0-gamma d x 0 1 m*gamma d x 1 m 0-Frame.coeff x 0 1 m*gamma d x m 1 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 1)*(-x 1)+(d 1)*(x 1))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 0)*(0:ℝ)+(d 0)*(0:ℝ)))) - (((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(-x 0)-(d 1)*(0:ℝ)+(d 0)*(x 0)))) - ((x 0) * ((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ))))) + ((((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 1)*(0:ℝ)+(d 1)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ)))) - (((2*(d 1))⁻¹*((d 1)*(x 1)-(d 0)*(0:ℝ)+(d 1)*(-x 1))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 1)*(-x 1)+(d 1)*(x 1)))) - ((x 1) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 1)*(-x 1)+(d 1)*(x 1))))) + ((((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 1)*(x 7)+(d 1)*(-x 7))) * ((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ)))) - (((2*(d 2))⁻¹*((d 2)*(x 2)-(d 0)*(x 6)+(d 1)*(-x 4))) * ((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2)))) - ((x 2) * ((2*(d 0))⁻¹*((d 0)*(-x 6)-(d 2)*(-x 2)+(d 1)*(x 4))))))=(1 : ℝ) • (x 0 * x 0) + (((d 1) * ((d 0))⁻¹) : ℝ) • (x 1 * x 1) + (((3 * (d 2) * ((d 0))⁻¹) / 4) : ℝ) • (x 2 * x 2) + ((((d 1) * ((d 0))⁻¹) / 2) : ℝ) • (x 2 * x 4) + ((-1/2) : ℝ) • (x 2 * x 6) + (((d 1) * ((d 2))⁻¹) : ℝ) • (x 3 * x 7) + (((-(((d 0))⁻¹ * ((d 2))⁻¹ * ((d 1) ^ 2))) / 4) : ℝ) • (x 4 * x 4) + (((-((d 1) * ((d 2))⁻¹)) / 2) : ℝ) • (x 4 * x 6) + (((-((d 0) * ((d 2))⁻¹)) / 4) : ℝ) • (x 6 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((-(4 * ((x 0) ^ 2))) + (2 * (x 2) * (x 6)) - (4 * (x 3) * (x 7) * (d 1) * ((d 2))⁻¹) + (2 * (x 4) * (x 6) * (d 1) * ((d 2))⁻¹) + ((d 0) * ((d 2))⁻¹ * ((x 6) ^ 2))) / 4), (((4 * (d 0) * ((x 0) ^ 2)) + (((d 2))⁻¹ * ((x 2) ^ 2) * ((d 2) ^ 2)) - ((d 2) * ((x 2) ^ 2)) - (2 * (x 2) * (x 6) * (d 0)) + (4 * (x 3) * (x 7) * (d 0) * (d 1) * ((d 2))⁻¹) - (2 * (x 4) * (x 6) * (d 0) * (d 1) * ((d 2))⁻¹) - (((d 2))⁻¹ * ((x 6) ^ 2) * ((d 0) ^ 2))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((-((d 2) * ((x 2) ^ 2))) / 4), ((((x 2) ^ 2) * ((d 2) ^ 2)) / 4)]
  trans scalarHorner ((d 2))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry10 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 10=expandedGeometry d x 10 := by
  change -(∑ m : Fin 3,(gamma d x 2 2 m*gamma d x 0 m 0-gamma d x 0 2 m*gamma d x 2 m 0-Frame.coeff x 0 2 m*gamma d x m 2 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 2)*(-x 5)+(d 2)*(x 5))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 0)*(0:ℝ)+(d 0)*(0:ℝ)))) - (((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(-x 3)-(d 2)*(0:ℝ)+(d 0)*(x 3)))) - ((x 3) * ((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ))))) + ((((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 2)*(-x 8)+(d 2)*(x 8))) * ((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ)))) - (((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2))) * ((2*(d 0))⁻¹*((d 0)*(-x 6)-(d 2)*(-x 2)+(d 1)*(x 4)))) - ((x 4) * ((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2))))) + ((((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 2)*(0:ℝ)+(d 2)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ)))) - (((2*(d 2))⁻¹*((d 2)*(x 5)-(d 0)*(0:ℝ)+(d 2)*(-x 5))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 2)*(-x 5)+(d 2)*(x 5)))) - ((x 5) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 2)*(-x 5)+(d 2)*(x 5))))))=((-((d 2) * ((d 1))⁻¹)) : ℝ) • (x 0 * x 8) + (((-(((d 0))⁻¹ * ((d 1))⁻¹ * ((d 2) ^ 2))) / 4) : ℝ) • (x 2 * x 2) + ((((d 2) * ((d 0))⁻¹) / 2) : ℝ) • (x 2 * x 4) + ((((d 2) * ((d 1))⁻¹) / 2) : ℝ) • (x 2 * x 6) + (1 : ℝ) • (x 3 * x 3) + (((3 * (d 1) * ((d 0))⁻¹) / 4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (((d 2) * ((d 0))⁻¹) : ℝ) • (x 5 * x 5) + (((-((d 0) * ((d 1))⁻¹)) / 4) : ℝ) • (x 6 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((4 * (x 0) * (x 8) * (d 2) * ((d 1))⁻¹) - (2 * (x 2) * (x 6) * (d 2) * ((d 1))⁻¹) - (4 * ((x 3) ^ 2)) - (2 * (x 4) * (x 6)) + ((d 0) * ((d 1))⁻¹ * ((x 6) ^ 2))) / 4), (((-(4 * (x 0) * (x 8) * (d 0) * (d 2) * ((d 1))⁻¹)) + (2 * (x 2) * (x 6) * (d 0) * (d 2) * ((d 1))⁻¹) + (4 * (d 0) * ((x 3) ^ 2)) + (((d 1))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)) - ((d 1) * ((x 4) ^ 2)) + (2 * (x 4) * (x 6) * (d 0)) - (((d 1))⁻¹ * ((x 6) ^ 2) * ((d 0) ^ 2))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((-((d 1) * ((x 4) ^ 2))) / 4), ((((x 4) ^ 2) * ((d 1) ^ 2)) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry11 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 11=expandedGeometry d x 11 := by
  change -(∑ m : Fin 3,(gamma d x 2 2 m*gamma d x 1 m 1-gamma d x 1 2 m*gamma d x 2 m 1-Frame.coeff x 1 2 m*gamma d x m 2 1))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 2)*(-x 5)+(d 2)*(x 5))) * ((2*(d 1))⁻¹*((d 1)*(-x 1)-(d 1)*(x 1)+(d 0)*(0:ℝ)))) - (((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2))) * ((2*(d 1))⁻¹*((d 1)*(-x 4)-(d 2)*(x 2)+(d 0)*(x 6)))) - ((x 6) * ((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2))))) + ((((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 2)*(-x 8)+(d 2)*(x 8))) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 1)*(0:ℝ)+(d 1)*(0:ℝ)))) - (((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ))) * ((2*(d 1))⁻¹*((d 1)*(-x 7)-(d 2)*(0:ℝ)+(d 1)*(x 7)))) - ((x 7) * ((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ))))) + ((((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 2)*(0:ℝ)+(d 2)*(0:ℝ))) * ((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ)))) - (((2*(d 2))⁻¹*((d 2)*(x 8)-(d 1)*(0:ℝ)+(d 2)*(-x 8))) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 2)*(-x 8)+(d 2)*(x 8)))) - ((x 8) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 2)*(-x 8)+(d 2)*(x 8))))))=(((d 2) * ((d 0))⁻¹) : ℝ) • (x 1 * x 5) + (((-(((d 0))⁻¹ * ((d 1))⁻¹ * ((d 2) ^ 2))) / 4) : ℝ) • (x 2 * x 2) + (((-((d 2) * ((d 0))⁻¹)) / 2) : ℝ) • (x 2 * x 4) + (((-((d 2) * ((d 1))⁻¹)) / 2) : ℝ) • (x 2 * x 6) + (((-((d 1) * ((d 0))⁻¹)) / 4) : ℝ) • (x 4 * x 4) + (1/2 : ℝ) • (x 4 * x 6) + (((3 * (d 0) * ((d 1))⁻¹) / 4) : ℝ) • (x 6 * x 6) + (1 : ℝ) • (x 7 * x 7) + (((d 2) * ((d 1))⁻¹) : ℝ) • (x 8 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((2 * (x 4) * (x 6) * (d 1) * ((d 1))⁻¹) - (2 * (x 4) * (x 6)) - ((d 0) * ((d 1))⁻¹ * ((x 6) ^ 2)) + (4 * (d 1) * ((d 1))⁻¹ * ((x 7) ^ 2)) - (4 * ((x 7) ^ 2))) / 4), (((4 * (x 1) * (x 5) * (d 1) * (d 2) * ((d 1))⁻¹) - (4 * (x 1) * (x 5) * (d 2)) - (2 * (x 2) * (x 4) * (d 1) * (d 2) * ((d 1))⁻¹) + (2 * (x 2) * (x 4) * (d 2)) - (((d 1))⁻¹ * ((x 4) ^ 2) * ((d 1) ^ 2)) + ((d 1) * ((x 4) ^ 2)) + (((d 1))⁻¹ * ((x 6) ^ 2) * ((d 0) ^ 2))) / 4)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(((-(4 * (x 1) * (x 5) * (d 2))) + (2 * (x 2) * (x 4) * (d 2)) + ((d 1) * ((x 4) ^ 2)) - (2 * (x 4) * (x 6) * (d 0)) - (4 * (d 0) * ((x 7) ^ 2))) / 4), (((d 1) * ((4 * (x 1) * (x 5) * (d 2)) - (2 * (x 2) * (x 4) * (d 2)) - ((d 1) * ((x 4) ^ 2)) + (2 * (x 4) * (x 6) * (d 0)) + (4 * (d 0) * ((x 7) ^ 2)))) / 4)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry12 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 12=expandedGeometry d x 12 := by
  change -(∑ m : Fin 3,(gamma d x 1 2 m*gamma d x 0 m 0-gamma d x 0 2 m*gamma d x 1 m 0-Frame.coeff x 0 1 m*gamma d x m 2 0))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 0)*(0:ℝ)+(d 0)*(0:ℝ)))) - (((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(-x 0)-(d 1)*(0:ℝ)+(d 0)*(x 0)))) - ((x 0) * ((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ))))) + ((((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ))) * ((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ)))) - (((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2))) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 1)*(-x 1)+(d 1)*(x 1)))) - ((x 1) * ((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2))))) + ((((2*(d 2))⁻¹*((d 2)*(x 8)-(d 1)*(0:ℝ)+(d 2)*(-x 8))) * ((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ)))) - (((2*(d 2))⁻¹*((d 2)*(x 5)-(d 0)*(0:ℝ)+(d 2)*(-x 5))) * ((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2)))) - ((x 2) * ((2*(d 0))⁻¹*((d 0)*(0:ℝ)-(d 2)*(-x 5)+(d 2)*(x 5))))))=(1 : ℝ) • (x 0 * x 3) + ((-1) : ℝ) • (x 0 * x 7) + (((d 1) * ((d 0))⁻¹) : ℝ) • (x 1 * x 4) + (1 : ℝ) • (x 1 * x 6) + (((d 2) * ((d 0))⁻¹) : ℝ) • (x 2 * x 5)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [((-((x 0) * (x 3))) + ((x 0) * (x 7)) - ((x 1) * (x 6))), (((2 * (x 0) * (x 3) * (d 0)) - (2 * (x 0) * (x 7) * (d 0) * (d 1) * ((d 1))⁻¹) - ((x 1) * (x 2) * (d 1) * (d 2) * ((d 1))⁻¹) + ((x 1) * (x 2) * (d 2)) + ((x 1) * (x 4) * ((d 1))⁻¹ * ((d 1) ^ 2)) - ((x 1) * (x 4) * (d 1)) + ((x 1) * (x 6) * (d 0) * (d 1) * ((d 1))⁻¹) + ((x 1) * (x 6) * (d 0))) / 2)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(((2 * (x 0) * (x 7) * (d 0)) + ((x 1) * (x 2) * (d 2)) - ((x 1) * (x 4) * (d 1)) - ((x 1) * (x 6) * (d 0))) / 2), ((-((d 1) * ((2 * (x 0) * (x 7) * (d 0)) + ((x 1) * (x 2) * (d 2)) - ((x 1) * (x 4) * (d 1)) - ((x 1) * (x 6) * (d 0))))) / 2)]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry13 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 13=expandedGeometry d x 13 := by
  change -(∑ m : Fin 3,(gamma d x 1 2 m*gamma d x 0 m 1-gamma d x 0 2 m*gamma d x 1 m 1-Frame.coeff x 0 1 m*gamma d x m 2 1))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(x 6)-(d 1)*(-x 4)+(d 2)*(x 2))) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 0)*(x 0)+(d 0)*(-x 0)))) - (((2*(d 0))⁻¹*((d 0)*(x 3)-(d 0)*(-x 3)+(d 2)*(0:ℝ))) * ((2*(d 1))⁻¹*((d 1)*(-x 1)-(d 1)*(x 1)+(d 0)*(0:ℝ)))) - ((x 0) * ((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2))))) + ((((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ))) * ((2*(d 1))⁻¹*((d 1)*(x 1)-(d 0)*(0:ℝ)+(d 1)*(-x 1)))) - (((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2))) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 1)*(0:ℝ)+(d 1)*(0:ℝ)))) - ((x 1) * ((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ))))) + ((((2*(d 2))⁻¹*((d 2)*(x 8)-(d 1)*(0:ℝ)+(d 2)*(-x 8))) * ((2*(d 1))⁻¹*((d 1)*(x 4)-(d 0)*(-x 6)+(d 2)*(-x 2)))) - (((2*(d 2))⁻¹*((d 2)*(x 5)-(d 0)*(0:ℝ)+(d 2)*(-x 5))) * ((2*(d 1))⁻¹*((d 1)*(x 7)-(d 1)*(-x 7)+(d 2)*(0:ℝ)))) - ((x 2) * ((2*(d 1))⁻¹*((d 1)*(0:ℝ)-(d 2)*(-x 8)+(d 2)*(x 8))))))=(1 : ℝ) • (x 0 * x 4) + (((d 0) * ((d 1))⁻¹) : ℝ) • (x 0 * x 6) + ((-1) : ℝ) • (x 1 * x 3) + (1 : ℝ) • (x 1 * x 7) + (((d 2) * ((d 1))⁻¹) : ℝ) • (x 2 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((-((x 0) * (x 2) * (d 2) * ((d 1))⁻¹)) + ((x 0) * (x 4) * (d 1) * ((d 1))⁻¹) - (2 * (x 0) * (x 4)) - ((x 0) * (x 6) * (d 0) * ((d 1))⁻¹) + (2 * (x 1) * (x 3)) + (2 * (x 1) * (x 7) * (d 1) * ((d 1))⁻¹) - (2 * (x 1) * (x 7))) / 2), (((d 0) * ((d 1))⁻¹ * (((x 0) * (x 2) * (d 2)) + ((x 0) * (x 4) * (d 1)) + ((x 0) * (x 6) * (d 0)) - (2 * (x 1) * (x 3) * (d 1)))) / 2)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [(-((d 0) * (((x 0) * (x 4)) - ((x 1) * (x 3)) + ((x 1) * (x 7))))), ((d 0) * (d 1) * (((x 0) * (x 4)) - ((x 1) * (x 3)) + ((x 1) * (x 7))))]
  trans scalarHorner ((d 1))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit1
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry14 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 14=expandedGeometry d x 14 := by
  change -(∑ m : Fin 3,(gamma d x 2 1 m*gamma d x 0 m 2-gamma d x 0 1 m*gamma d x 2 m 2-Frame.coeff x 0 2 m*gamma d x m 1 2))=_
  rw [Fin.sum_univ_three]
  change  -(((((2*(d 0))⁻¹*((d 0)*(-x 6)-(d 2)*(-x 2)+(d 1)*(x 4))) * ((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 0)*(x 3)+(d 0)*(-x 3)))) - (((2*(d 0))⁻¹*((d 0)*(x 0)-(d 0)*(-x 0)+(d 1)*(0:ℝ))) * ((2*(d 2))⁻¹*((d 2)*(-x 5)-(d 2)*(x 5)+(d 0)*(0:ℝ)))) - ((x 3) * ((2*(d 2))⁻¹*((d 2)*(x 2)-(d 0)*(x 6)+(d 1)*(-x 4))))) + ((((2*(d 1))⁻¹*((d 1)*(-x 7)-(d 2)*(0:ℝ)+(d 1)*(x 7))) * ((2*(d 2))⁻¹*((d 2)*(x 2)-(d 0)*(x 6)+(d 1)*(-x 4)))) - (((2*(d 1))⁻¹*((d 1)*(x 1)-(d 0)*(0:ℝ)+(d 1)*(-x 1))) * ((2*(d 2))⁻¹*((d 2)*(-x 8)-(d 2)*(x 8)+(d 1)*(0:ℝ)))) - ((x 4) * ((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 1)*(x 7)+(d 1)*(-x 7))))) + ((((2*(d 2))⁻¹*((d 2)*(-x 8)-(d 2)*(x 8)+(d 1)*(0:ℝ))) * ((2*(d 2))⁻¹*((d 2)*(x 5)-(d 0)*(0:ℝ)+(d 2)*(-x 5)))) - (((2*(d 2))⁻¹*((d 2)*(x 2)-(d 0)*(x 6)+(d 1)*(-x 4))) * ((2*(d 2))⁻¹*((d 2)*(0:ℝ)-(d 2)*(0:ℝ)+(d 2)*(0:ℝ)))) - ((x 5) * ((2*(d 2))⁻¹*((d 2)*(-x 8)-(d 2)*(x 8)+(d 1)*(0:ℝ))))))=((-1) : ℝ) • (x 0 * x 5) + (1 : ℝ) • (x 2 * x 3) + ((-((d 0) * ((d 2))⁻¹)) : ℝ) • (x 3 * x 6) + ((-((d 1) * ((d 2))⁻¹)) : ℝ) • (x 4 * x 7) + ((-1) : ℝ) • (x 5 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  apply sub_eq_zero.mp
  let cs0 : List ℝ := [(((2 * (x 0) * (x 5)) + ((x 2) * (x 3) * (d 2) * ((d 2))⁻¹) - (2 * (x 2) * (x 3)) - ((x 3) * (x 4) * (d 1) * ((d 2))⁻¹) + ((x 3) * (x 6) * (d 0) * ((d 2))⁻¹) - (2 * (x 5) * (x 8) * (d 2) * ((d 2))⁻¹) + (2 * (x 5) * (x 8))) / 2), ((-((d 0) * ((d 2))⁻¹ * ((2 * (x 0) * (x 5) * (d 2)) - ((x 2) * (x 3) * (d 2)) - ((x 3) * (x 4) * (d 1)) + ((x 3) * (x 6) * (d 0))))) / 2)]
  trans scalarHorner ((d 0))⁻¹ cs0
  · dsimp [cs0,scalarHorner]; ring
  apply scalar_horner_zero spec.unit0
  dsimp only [cs0,clearedHorner,List.length_cons,List.length_nil]
  let cs1 : List ℝ := [((d 0) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8)))), (-((d 0) * (d 2) * (((x 0) * (x 5)) - ((x 2) * (x 3)) + ((x 5) * (x 8)))))]
  trans scalarHorner ((d 2))⁻¹ cs1
  · dsimp [cs1,scalarHorner]; ring
  apply scalar_horner_zero spec.unit2
  dsimp only [cs1,clearedHorner,List.length_cons,List.length_nil]
  ring

private theorem realGeometry15 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 15=expandedGeometry d x 15 := by
  change (∑ m : Fin 3,(Frame.coeff x 0 1 m*Frame.force x 0 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 0) * (-x 1-x 5))) + (((x 1) * (-x 0))) + (((x 2) * (-x 3))))=((-2) : ℝ) • (x 0 * x 1) + ((-1) : ℝ) • (x 0 * x 5) + ((-1) : ℝ) • (x 2 * x 3)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry16 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 16=expandedGeometry d x 16 := by
  change (∑ m : Fin 3,(Frame.coeff x 0 2 m*Frame.force x 0 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 3) * (-x 1-x 5))) + (((x 4) * (-x 0))) + (((x 5) * (-x 3))))=((-1) : ℝ) • (x 0 * x 4) + ((-1) : ℝ) • (x 1 * x 3) + ((-2) : ℝ) • (x 3 * x 5)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry17 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 17=expandedGeometry d x 17 := by
  change (∑ m : Fin 3,(Frame.coeff x 1 2 m*Frame.force x 0 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 6) * (-x 1-x 5))) + (((x 7) * (-x 0))) + (((x 8) * (-x 3))))=((-1) : ℝ) • (x 0 * x 7) + ((-1) : ℝ) • (x 1 * x 6) + ((-1) : ℝ) • (x 3 * x 8) + ((-1) : ℝ) • (x 5 * x 6)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry18 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 18=expandedGeometry d x 18 := by
  change (∑ m : Fin 3,(Frame.coeff x 0 1 m*Frame.force x 1 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 0) * (x 1))) + (((x 1) * (x 0-x 8))) + (((x 2) * (-x 7))))=(2 : ℝ) • (x 0 * x 1) + ((-1) : ℝ) • (x 1 * x 8) + ((-1) : ℝ) • (x 2 * x 7)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry19 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 19=expandedGeometry d x 19 := by
  change (∑ m : Fin 3,(Frame.coeff x 0 2 m*Frame.force x 1 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 3) * (x 1))) + (((x 4) * (x 0-x 8))) + (((x 5) * (-x 7))))=(1 : ℝ) • (x 0 * x 4) + (1 : ℝ) • (x 1 * x 3) + ((-1) : ℝ) • (x 4 * x 8) + ((-1) : ℝ) • (x 5 * x 7)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

private theorem realGeometry20 (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) :
    fibreGeometry d x 20=expandedGeometry d x 20 := by
  change (∑ m : Fin 3,(Frame.coeff x 1 2 m*Frame.force x 1 m))=_
  rw [Fin.sum_univ_three]
  change ((((x 6) * (x 1))) + (((x 7) * (x 0-x 8))) + (((x 8) * (-x 7))))=(1 : ℝ) • (x 0 * x 7) + (1 : ℝ) • (x 1 * x 6) + ((-2) : ℝ) • (x 7 * x 8)
  simp only [smul_eq_mul,mul_inv_rev]
  ring

/-- Direct expansion of all 21 real geometric right-hand sides from the connection formula. -/
theorem real_geometry_expansion (d : V) (spec : Spectrum d) (x : Fin 9 → ℝ) (s : Fin 21) :
    fibreGeometry d x s=expandedGeometry d x s := by
  fin_cases s
  · exact realGeometry0 d spec x
  · exact realGeometry1 d spec x
  · exact realGeometry2 d spec x
  · exact realGeometry3 d spec x
  · exact realGeometry4 d spec x
  · exact realGeometry5 d spec x
  · exact realGeometry6 d spec x
  · exact realGeometry7 d spec x
  · exact realGeometry8 d spec x
  · exact realGeometry9 d spec x
  · exact realGeometry10 d spec x
  · exact realGeometry11 d spec x
  · exact realGeometry12 d spec x
  · exact realGeometry13 d spec x
  · exact realGeometry14 d spec x
  · exact realGeometry15 d spec x
  · exact realGeometry16 d spec x
  · exact realGeometry17 d spec x
  · exact realGeometry18 d spec x
  · exact realGeometry19 d spec x
  · exact realGeometry20 d spec x

end
end Ericksen.Plane
