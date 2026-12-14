import Ericksen.AngularCofactorFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Partial derivative of D with respect to u at fixed s. -/
def transverseU (L u s : ℝ) := 4*(2*u-L+1/u^2)/s

/-- Partial derivative of D with respect to s at fixed u. -/
def transverseS (L K u s : ℝ) := -4*(u^2-L*u+K-1/u)/s^2

/-- Partial derivative of A with respect to u at fixed s. -/
def longitudinalU (L u s : ℝ) := -L/u^2+s/(2*u^3)-transverseU L u s

/-- Partial derivative of A with respect to s at fixed u. -/
def longitudinalS (L K u s : ℝ) := -1/(4*u^2)-transverseS L K u s

/-- The coefficient M_u obtained by differentiating the signed off-diagonal
entry on its nonzero branch. -/
def shearU (L u s A M D : ℝ) := (D*longitudinalU L u s+A*transverseU L u s+3/u^4)/(2*M)

/-- The coefficient M_s of the same signed branch at fixed u. -/
def shearS (L K u s A M D : ℝ) := (D*longitudinalS L K u s+A*transverseS L K u s)/(2*M)

/-- Chain rules for the two explicit reconstructed coefficients for arbitrary
differentiable (u,s) curves away from their two denominators. -/
theorem diagonal_shape_chain {U S : ℝ → ℝ} {du ds : ℝ} (L K : ℝ)
    (hu : HasDerivAt U du 0) (hs : HasDerivAt S ds 0) (nu : U 0≠0) (ns : S 0≠0) :
    HasDerivAt (fun t=>transverseShape L K (U t) (S t))
        (transverseU L (U 0) (S 0)*du+transverseS L K (U 0) (S 0)*ds) 0 ∧
    HasDerivAt (fun t=>longitudinalShape L K (U t) (S t))
        (longitudinalU L (U 0) (S 0)*du+longitudinalS L K (U 0) (S 0)*ds) 0 := by
  have inv:= (hasDerivAt_const (0:ℝ) (1:ℝ)).div hu nu
  have d:=((((((hu.pow 2).sub (hu.const_mul L)).add_const K).sub inv).const_mul 4).div hs ns).const_add 1
  have D : HasDerivAt (fun t=>transverseShape L K (U t) (S t))
      (transverseU L (U 0) (S 0)*du+transverseS L K (U 0) (S 0)*ds) 0 := by
    convert d using 1
    unfold transverseU transverseS;field_simp [nu,ns];ring
  refine ⟨D,?_⟩
  have A:=((((hasDerivAt_const (0:ℝ) L).div hu nu).sub_const 1).sub
    (hs.div ((hu.pow 2).const_mul 4) (by simp [nu])))
  convert A.sub D using 1
  unfold longitudinalU longitudinalS;field_simp [nu,ns];ring

/-- The differentiated determinant fixes both partials of a smooth signed
shear along any parameter curve on which M does not vanish at the mark. -/
theorem shear_shape_chain {U S M : ℝ → ℝ} {du ds : ℝ} (L K : ℝ)
    (hu : HasDerivAt U du 0) (hs : HasDerivAt S ds 0) (nu : U 0≠0) (ns : S 0≠0)
    (sm : DifferentiableAt ℝ M 0) (nm : M 0≠0)
    (det : ∀ᶠ t in 𝓝 0,M t^2=longitudinalShape L K (U t) (S t)*transverseShape L K (U t) (S t)-1/U t^3) :
    let u:=U 0
    let s:=S 0
    let A:=longitudinalShape L K u s
    let D:=transverseShape L K u s
    HasDerivAt M (shearU L u s A (M 0) D*du+shearS L K u s A (M 0) D*ds) 0 := by
  intro u s A D
  obtain ⟨d,a⟩:=diagonal_shape_chain L K hu hs nu ns
  have h:=(a.mul d).sub ((hasDerivAt_const (0:ℝ) (1:ℝ)).div (hu.pow 3) (pow_ne_zero 3 nu))
  have cmp:=((sm.hasDerivAt.pow 2).unique (h.congr_of_eventuallyEq det))
  convert sm.hasDerivAt using 1
  dsimp only [shearU,shearS,u,s,A,D]
  linear_combination (norm := (field_simp [nm,nu] <;> ring)) -(1/(2*M 0))*cmp

end
end Ericksen.Plane.Dilation
