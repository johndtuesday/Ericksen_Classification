import Ericksen.Cartesian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
namespace Ericksen.OneTwist
open Set Polynomial
noncomputable section

/-- Integrating the constant curvature reading twice on a connected real
interval gives the quadratic profile with its actual leading coefficient. -/
theorem tangent_quadratic_profile {a z h : ℝ} {U : ℝ → ℝ}
    (first : ∀ x ∈ Ioo a z,DifferentiableAt ℝ U x)
    (second : ∀ x ∈ Ioo a z,HasDerivAt (deriv U) (2*h) x) :
    ∃ m c : ℝ,∀ x ∈ Ioo a z,U x=h*x^2+m*x+c := by
  have lin (x : ℝ) : HasDerivAt (fun t : ℝ=>2*h*t) (2*h) x := by
    simpa using (hasDerivAt_id x).const_mul (2*h)
  obtain ⟨m,hm⟩:=isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun x hx=>(second x hx).differentiableAt.differentiableWithinAt)
    (fun x _=>(lin x).differentiableAt.differentiableWithinAt)
    (fun x hx=>(second x hx).deriv.trans (lin x).deriv.symm)
  have quad (x : ℝ) : HasDerivAt (fun t : ℝ=>h*t^2+m*t) (2*h*x+m) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul h).add ((hasDerivAt_id x).const_mul m) using 1
    simp
    ring
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (fun x hx=>(first x hx).differentiableWithinAt)
    (fun x _=>(quad x).differentiableAt.differentiableWithinAt)
    (fun x hx=>(hm hx).trans (quad x).deriv.symm)
  exact ⟨m,c,fun _ hx=>hc hx⟩

/-- A quadratic J forces degree ten on the right of the cleared identity
in F.3.10. The left has degree at most eight even if A or D vanishes. -/
theorem tangent_profile_degree_obstruction {a z A D delta k : ℝ} (openInterval : a<z)
    (nonzero : k≠0) (J : ℝ[X]) (quadratic : J.natDegree=2)
    (profile : ∀ x ∈ Ioo a z,(A*x^2-D)^2*(delta-(J.eval x)^2)=k*x^6*(J.eval x)^2) : False := by
  let shape : ℝ[X] := C A * X^2-C D
  let left := shape^2*(C delta-J^2)
  let right := C k*(X^6*J^2)
  have identity : left=right := Polynomial.eq_of_infinite_eval_eq _ _ ((Ioo_infinite openInterval).mono (by
    intro x hx
    simpa [left,right,shape,mul_assoc] using profile x hx))
  have bound : shape.natDegree≤2 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_C_mul_X_pow_le _ _) (by simp)
  have leftBound : left.natDegree≤8 := by
    have h := natDegree_sub_le (C delta) (J^2)
    have h' := natDegree_mul_le (p:=shape^2) (q:=C delta-J^2)
    simp only [natDegree_C,natDegree_pow,quadratic] at h h'
    change (shape^2*(C delta-J^2)).natDegree≤8
    omega
  have jn : J≠0 := by intro zero;simp [zero] at quadratic
  have exactDegree : right.natDegree=10 := by
    simp [right,natDegree_C_mul nonzero,natDegree_mul (pow_ne_zero 6 X_ne_zero) (pow_ne_zero 2 jn),
      natDegree_pow,quadratic]
  rw [identity,exactDegree] at leftBound
  omega

/-- The analytic profile contradiction on any nonempty positive interval:
the trace/determinant, commutation, and curvature readings exclude b ≠ 0
for either signature. The stated equations are the inputs in the leaf chart. -/
theorem tangent_killing_profile_impossible {a z A D b ex ez sigma delta : ℝ} {U W : ℝ → ℝ}
    (width : a<z) (positive : ∀ x ∈ Ioo a z,0<x) (bx : b≠0) (sx : ex^2=1) (sz : ez^2=1)
    (reg : ∀ x ∈ Ioo a z,DifferentiableAt ℝ U x)
    (curvature : ∀ x ∈ Ioo a z,HasDerivAt (deriv U) (2*b^2) x)
    (spectral : ∀ x ∈ Ioo a z,(ez*U x-sigma/2)^2+ex*ez*(W x)^2=delta)
    (commute : ∀ x ∈ Ioo a z,ex*(A/x-D/x^3)*W x= -2*ex*b*(ez*U x-sigma/2)) : False := by
  have hx : ex≠0 := by intro h;simp [h] at sx
  have hz : ez≠0 := by intro h;simp [h] at sz
  obtain ⟨m,c,form⟩:=tangent_quadratic_profile reg curvature
  let J : ℝ[X] := C (ez*b^2)*X^2+(C (ez*m)*X+C (ez*c-sigma/2))
  have degree : J.natDegree=2 := by
    have lower : (C (ez*m)*X+C (ez*c-sigma/2)).natDegree≤1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C];decide)
    have lead := natDegree_C_mul_X_pow 2 (ez*b^2) (mul_ne_zero hz (pow_ne_zero 2 bx))
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans lead
  apply tangent_profile_degree_obstruction width (A:=A) (D:=D) (delta:=delta) (k:=4*ex*ez*b^2) (by positivity) J degree
  intro x xx
  have evalJ : J.eval x=ez*U x-sigma/2 := by simp [J,form x xx];ring
  rw [evalJ]
  have xc : x≠0 := (positive x xx).ne'
  have h := mul_left_cancel₀ hx (show ex*((A/x-D/x^3)*W x)=ex*(-2*b*(ez*U x-sigma/2)) by
    linear_combination commute x xx)
  field_simp [xc] at h
  have cleared : (A*x^2-D)*W x = -2*b*x^3*(ez*U x-sigma/2) := by
    apply mul_left_cancel₀ xc
    linear_combination h/2
  have spectralRow := spectral x xx
  linear_combination -(A*x^2-D)^2*spectralRow +
    ex*ez*((A*x^2-D)*W x-2*b*x^3*(ez*U x-sigma/2))*cleared
end
end Ericksen.OneTwist
