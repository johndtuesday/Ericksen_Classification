import Ericksen.CylindricalOrbitLabels

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Convert cylindrical readings to signed area and the two independent
motion times. This inverse of the angular–axial rate matrix allows either
angular rate, or either axial rate, to vanish. -/
def cylinderRateCoordinates (r k d a b : ℝ) (v : V) : V :=
  ![(k*b-d*a)/2*((v 0)^2-r^2),(b*v 1-d*v 2)/(k*b-d*a),(k*v 2-a*v 1)/(k*b-d*a)]

/-- Smoothness and the full Cartesian derivative of the area and motion
coordinates, including the radial factor in the first derivative. -/
theorem cylinder_rate_coordinates_jet (r k d a b : ℝ) :
    let L:=cylinderRateCoordinates r k d a b
    ContDiff ℝ ∞ L ∧ ∀ v w : V, fderiv ℝ L v w=
      ![(k*b-d*a)*v 0*w 0,(b*w 1-d*w 2)/(k*b-d*a),(k*w 2-a*w 1)/(k*b-d*a)] := by
  let pr (i:Fin 3):=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ)
  have smooth : ContDiff ℝ ∞ (cylinderRateCoordinates r k d a b):=by
    apply contDiff_pi.mpr;intro i;fin_cases i
    · exact contDiff_const.mul (((pr 0).contDiff.pow 2).sub contDiff_const)
    · exact ((contDiff_const.mul (pr 1).contDiff).sub (contDiff_const.mul (pr 2).contDiff)).div_const _
    · exact ((contDiff_const.mul (pr 2).contDiff).sub (contDiff_const.mul (pr 1).contDiff)).div_const _
  refine ⟨smooth,fun v w=>?_⟩
  have cols (i : Fin 3):=DFunLike.congr_fun ((hasFDerivAt_pi'.mp ((smooth.differentiable (by decide) v).hasFDerivAt) i).fderiv) w
  ext i;fin_cases i
  · have h:=((((hasDerivAt_pow 2 (v 0)).comp_hasFDerivAt v (pr 0).hasFDerivAt).sub_const (r^2)).const_mul ((k*b-d*a)/2))
    have e:=cols 0
    change fderiv ℝ (fun x:V=>(k*b-d*a)/2*((x 0)^2-r^2)) v w=_ at e
    refine e.symm.trans ((DFunLike.congr_fun h.fderiv w).trans ?_);change (k*b-d*a)/2*((2:ℝ)*v 0^(2-1)*w 0)=_;dsimp;ring
  · have h:=((((pr 1).hasFDerivAt (x:=v)).const_mul b).sub ((pr 2).hasFDerivAt.const_mul d)).const_mul (k*b-d*a)⁻¹
    have e:=cols 1
    change fderiv ℝ (fun x:V=>(b*x 1-d*x 2)/(k*b-d*a)) v w=_ at e
    simp only [div_eq_inv_mul] at e
    refine e.symm.trans ((DFunLike.congr_fun h.fderiv w).trans ?_);change (k*b-d*a)⁻¹*(b*w 1-d*w 2)=(b*w 1-d*w 2)/(k*b-d*a);ring
  · have h:=((((pr 2).hasFDerivAt (x:=v)).const_mul k).sub ((pr 1).hasFDerivAt.const_mul a)).const_mul (k*b-d*a)⁻¹
    have e:=cols 2
    change fderiv ℝ (fun x:V=>(k*x 2-a*x 1)/(k*b-d*a)) v w=_ at e
    simp only [div_eq_inv_mul] at e
    refine e.symm.trans ((DFunLike.congr_fun h.fderiv w).trans ?_);change (k*b-d*a)⁻¹*(k*w 2-a*w 1)=(k*w 2-a*w 1)/(k*b-d*a);ring

/-- Polar radius squared, angle, and axial height can all be recovered
exactly from the three area and motion coordinates. -/
theorem cylinder_rate_readback {r k d a b : ℝ} (live : k*b-d*a≠0) (v : V) :
    let L:=cylinderRateCoordinates r k d a b v
    r^2+2*L 0/(k*b-d*a)=(v 0)^2 ∧ k*L 1+d*L 2=v 1 ∧ a*L 1+b*L 2=v 2 := by
  dsimp [cylinderRateCoordinates];constructor
  · field_simp [live] <;> ring
  constructor <;> field_simp [live] <;> ring
end
end Ericksen.Variable
