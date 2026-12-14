import Ericksen.MarkedQuantitativeRadialLine

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- Real-linear reading of the two Cartesian horizontal components as a complex number. -/
def poleHorizontalCLM : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) + Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

/-- Evaluating the horizontal map recovers the Cartesian component convention. -/
theorem pole_horizontal_clm_apply (v : V) : poleHorizontalCLM v=poleHorizontalNumber v := rfl

/-- The signed horizontal component of a single local Cartesian director,
expressed in the rotating radial and azimuthal frame on a fixed-height plane. -/
def poleSignedReading (A : V → V) (h : ℝ) (y : P) :=
  poleLogFactor 0 (-1) y * poleHorizontalCLM (A (poleHeightMap h y))

/-- The degree minus-one angular factor undoes the ordinary polar basis rotation. -/
theorem pole_single_spin (y : P) : poleLogFactor 0 (-1) y=poleUndoSpin (y 1) := by
  unfold poleLogFactor poleUndoSpin;congr 1;push_cast;ring

/-- On a single Cartesian chart the horizontal trace of the Jacobian
is the real part of the Cartesian complex derivative of its horizontal reading. -/
theorem pole_horizontal_trace {A : V → V} {x : V} (reg : DifferentiableAt ℝ A x) :
    (poleHorizontalD (fun y => poleHorizontalCLM (A y)) x).re =
      vectorDiv A x-(fderiv ℝ A x (basisVector 2)) 2 := by
  let J:=fderiv ℝ A x
  have col (j : Fin 3) : partialD j (fun y => A y j) x=J (basisVector j) j :=
    congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j))
      (((ContinuousLinearMap.proj (R:=ℝ) j : V →L[ℝ] ℝ).hasFDerivAt.comp x reg.hasFDerivAt).fderiv)
  have cmp := (poleHorizontalCLM.hasFDerivAt.comp x reg.hasFDerivAt).fderiv
  unfold poleHorizontalD vectorDiv
  rw [Fin.sum_univ_three,col,col,col,show fderiv ℝ (fun y => poleHorizontalCLM (A y)) x=_ from cmp]
  simp [poleHorizontalCLM,Complex.mul_re,Complex.mul_im,J]

/-- The log derivative of the derotated signed reading gives the horizontal
divergence times radius after restoring the radial frame term. -/
theorem pole_signed_log_trace {A : V → V} (h : ℝ) (p : P) (reg : DifferentiableAt ℝ A (poleHeightMap h p)) :
    (poleLogD (poleSignedReading A h) p).re =
      Real.exp (p 0)*(vectorDiv A (poleHeightMap h p)-(fderiv ℝ A (poleHeightMap h p) (basisVector 2)) 2)
        - dot (tubeRadialUnit (p 1)) (A (poleHeightMap h p)) := by
  let F (y : V) := poleHorizontalCLM (A y)
  have d : DifferentiableAt ℝ F (poleHeightMap h p):=poleHorizontalCLM.differentiableAt.comp _ reg
  have chain:=pole_log_cartesian_first h d
  have product:=pole_log_factor_mul 0 (-1) 1 1 p
  norm_num at product
  have radial : poleLogFactor 1 0 p=(Real.exp (p 0):ℂ) := by simp [poleLogFactor]
  have combined : poleLogD (poleSignedReading A h) p =
      -poleSignedReading A h p+(Real.exp (p 0):ℂ)*poleHorizontalD F (poleHeightMap h p) := by
    change poleLogD (fun y => poleLogFactor 0 (-1) y*(F ∘ poleHeightMap h) y) p=_
    rw [pole_logD_mul ((pole_log_factor_smooth ..).differentiable (by simp) p)
      (d.comp p ((pole_height_smooth h).differentiable (by simp) p)),pole_log_factor_derivative,chain,←mul_assoc,product,radial]
    simp [poleSignedReading,F,Function.comp_apply]
  have re : (poleSignedReading A h p).re=dot (tubeRadialUnit (p 1)) (A (poleHeightMap h p)) := by
    rw [poleSignedReading,pole_single_spin,pole_horizontal_clm_apply,pole_horizontal_real_radial]
  rw [combined,Complex.add_re,Complex.neg_re,re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pole_horizontal_trace reg]
  ring
end
end Ericksen.Plane.Dilation
