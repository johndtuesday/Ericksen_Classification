import Ericksen.QuadraticProfileJets
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace Ericksen.OneTwist
open Filter Topology Polynomial Set
noncomputable section

/-- S=m+2nZ, defined in the independent signed-root coordinate. -/
def profileSlope (m n : ℝ) : ℝ[X] := C m+2*C n*X

/-- The denominator D from the one-variable curvature computation. -/
def profileDenominator (m n : ℝ) : ℝ[X] := C (m^2)+C (10*m*n)*X+C (8*n^2)*X^2

/-- Numerator of the rational expression R=T²/f on p. 88. -/
def profileNumerator (m n u v c : ℝ) : ℝ[X] :=
  let S:=profileSlope m n
  2*S^2*(C c*X-S*(C u+C v*X))

/-- The rational function in (D.4), evaluated at a real argument away
from the roots of its denominator. -/
def profileQuotient (m n u v c x : ℝ) := (profileNumerator m n u v c).eval x/(profileDenominator m n).eval x

/-- The polynomial obtained by clearing 2Z(m+nZ)D² in (D.4). -/
def profileResidual (m n u v c : ℝ) : ℝ[X] :=
  let S:=profileSlope m n
  let D:=profileDenominator m n
  let N:=profileNumerator m n u v c
  2*X*(C m+C n*X)*(N.derivative*D-N*D.derivative)+S*N*D-2*C c*X*S*D^2

/-- D is a nonzero polynomial whenever f²=mz+nz² at one positive
shear amplitude. This does not require m and n separately nonzero. -/
theorem profile_denominator_nonzero {m n z f : ℝ} (nz : f≠0) (sq : f^2=m*z+n*z^2) :
    profileDenominator m n≠0 := by
  intro eq
  have at0:=congrArg (Polynomial.eval 0) eq
  have at1:=congrArg (Polynomial.eval 1) eq
  simp [profileDenominator] at at0
  simp [profileDenominator,at0] at at1
  simp [at0,at1,nz] at sq

/-- Data for one separated physical profile, including its measured
curvature, the two first-order flow equations, and the active factors. -/
def oneVariableProfile (f z T : ℝ → ℝ) (m n u v c r : ℝ) : Prop :=
  ∀ x∈Ioo (-r) r,0<f x ∧ z x≠0 ∧ T x≠0 ∧ HasDerivAt f (z x*T x) x ∧
    HasDerivAt T (c*z x^2) x ∧ DifferentiableAt ℝ z x ∧
    f x^2=m*z x+n*z x^2 ∧ shearCurvatureProfile f z x=u*z x+v*z x^2

/-- On the physical profile, z' never vanishes and D(z) T²=N(z) f.
The cleared relation holds even at roots of D. -/
theorem measured_rational_profile {f z T : ℝ → ℝ} {m n u v c r x : ℝ}
    (p : oneVariableProfile f z T m n u v c r) (hx : x∈Ioo (-r) r) :
    let S:=m+2*n*z x
    S≠0 ∧ deriv z x≠0 ∧ deriv z x=2*f x*z x*T x/S ∧
      (profileDenominator m n).eval (z x)*T x^2=(profileNumerator m n u v c).eval (z x)*f x := by
  have near : ∀ᶠ t in 𝓝 x,t∈Ioo (-r) r:=isOpen_Ioo.mem_nhds hx
  have jets:=quadratic_profile_curvature (near.mono fun t ht=>by
    obtain ⟨fp,zp,tp,df,dT,dz,sq,_⟩:=p t ht;exact ⟨fp,zp,tp,df,dT,dz,sq⟩)
  obtain ⟨fp,zp,_,_,_,_,_,curve⟩:=p x hx
  obtain ⟨sn,dn,ds,read⟩:=jets
  refine ⟨sn,dn,ds,?_⟩
  rw [curve] at read
  simp only [profileDenominator,profileNumerator,profileSlope,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat]
  linear_combination (norm := (field_simp [sn,zp,fp.ne'];ring)) (2*f x*(m+2*n*z x)^3/z x)*read

/-- At a physical point where D is nonzero, differentiating
R(z) f=T² yields the actual rational differential equation at z and
the vanishing of its cleared polynomial. -/
theorem measured_residual_zero {f z T : ℝ → ℝ} {m n u v c r x : ℝ}
    (p : oneVariableProfile f z T m n u v c r) (hx : x∈Ioo (-r) r)
    (dn : (profileDenominator m n).eval (z x)≠0) :
    (profileResidual m n u v c).eval (z x)=0 := by
  let N:=profileNumerator m n u v c
  let D:=profileDenominator m n
  let S:=m+2*n*z x
  let R:=fun t=>N.eval t/D.eval t
  obtain ⟨fp,zp,tp,df,dT,dz,sq,_⟩:=p x hx
  obtain ⟨sn,_,speed,_⟩:=measured_rational_profile p hx
  have nz : ∀ᶠ t in 𝓝 x,D.eval (z t)≠0:=(D.continuousAt.comp dz.continuousAt).eventually_ne dn
  have loc : (fun t=>R (z t)*f t) =ᶠ[𝓝 x] fun t=>T t^2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx,nz] with t ht nt
    have h:=(measured_rational_profile p ht).2.2.2
    change N.eval (z t)/D.eval (z t)*f t=_
    linear_combination (norm := (field_simp [nt];ring)) -h/(D.eval (z t))
  have derivative:=(((N.hasDerivAt (z x)).div (D.hasDerivAt (z x)) dn).comp x dz.hasDerivAt).mul df
  have eq:=derivative.unique ((dT.pow 2).congr_of_eventuallyEq loc)
  change ((N.derivative.eval (z x)*D.eval (z x)-N.eval (z x)*D.derivative.eval (z x))/(D.eval (z x))^2*
    deriv z x)*f x+R (z x)*(z x*T x)=2*T x^(2-1)*(c*z x^2) at eq
  rw [speed] at eq
  have res : 2*f x^2*(N.derivative.eval (z x)*D.eval (z x)-N.eval (z x)*D.derivative.eval (z x))+
      S*N.eval (z x)*D.eval (z x)-2*c*z x*S*(D.eval (z x))^2=0 := by
    dsimp only [R] at eq
    change _=2*T x^(2-1)*(c*z x^2) at eq
    change _*(2*f x*z x*T x/S)*f x+_=_ at eq
    have ns : S≠0:=sn
    linear_combination (norm := (field_simp [ns,dn,zp,tp];ring)) (S*(D.eval (z x))^2/(z x*T x))*eq
  rw [sq] at res
  simp only [profileResidual,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_ofNat,eval_X,profileSlope] at *
  linear_combination (norm := (dsimp only [S,N,D,profileSlope] at *;simp only [eval_add,eval_mul,eval_ofNat,eval_C,eval_X] at *;ring)) res

/-- Equation (D.4) as a polynomial identity over the entire real
coordinate, starting with a genuine open interval. A nonconstant
continuous z cannot lie locally in the finite roots of D times the
residual. Cancellation of D is justified independently. -/
theorem profile_rational_identity {f z T : ℝ → ℝ} {m n u v c r : ℝ} (hr : 0<r)
    (p : oneVariableProfile f z T m n u v c r) : profileResidual m n u v c=0 := by
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨fp,_,_,_,_,dz,sq,_⟩:=p 0 hz
  have den:=profile_denominator_nonzero fp.ne' sq
  by_contra bad
  let P:=profileDenominator m n*profileResidual m n u v c
  have zeros : ∀ᶠ t in 𝓝 0,P.eval (z t)=0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    rw [show P.eval (z t)=_ from eval_mul]
    by_cases h : (profileDenominator m n).eval (z t)=0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_right _ (measured_residual_zero p ht h)
  have fixed:=locally_constant_of_polynomial P (mul_ne_zero den bad) dz.continuousAt zeros
  exact (measured_rational_profile p hz).2.1 (((hasDerivAt_const 0 (z 0)).congr_of_eventuallyEq fixed).deriv)

/-- At every real regular value, the quotient of the two printed
polynomials satisfies (D.4) with the Cartesian real derivative. -/
theorem profile_quotient_equation {m n u v c x : ℝ} (id : profileResidual m n u v c=0)
    (nx : x≠0) (nq : m+n*x≠0) (nd : (profileDenominator m n).eval x≠0) :
    deriv (profileQuotient m n u v c) x+(m+2*n*x)/(2*x*(m+n*x))*profileQuotient m n u v c x=
      c*(m+2*n*x)/(m+n*x) := by
  let N:=profileNumerator m n u v c
  let D:=profileDenominator m n
  have jet:=((N.hasDerivAt x).div (D.hasDerivAt x) nd).deriv
  have res:=congrArg (Polynomial.eval x) id
  simp only [profileResidual,profileSlope,eval_zero,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_ofNat] at res
  change deriv (fun t=>N.eval t/D.eval t) x+_*(N.eval x/D.eval x)=_
  rw [jet]
  linear_combination (norm := (field_simp [nx,nq,nd];ring)) res/(2*x*(m+n*x)*(D.eval x)^2)
end
end Ericksen.OneTwist
