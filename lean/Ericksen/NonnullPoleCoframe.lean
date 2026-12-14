import Ericksen.NonnullPoleClock
import Ericksen.MiddlePolePrimitive
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Simultaneous change of clock, radial lapse, and centered height.
The height normalization additionally includes the constant spectral scale. -/
def properPoleMap (n : Fin 3) (T h : ℝ → ℝ) (g : ℝ) (l Z : V → ℝ) (y : V) : V :=
  ![T (y n),l y/h (y n),Z y/(g*h (y n))]

/-- A scalar divided by a time-dependent scale has its original tangential
differential divided by the same scale. -/
theorem pole_scaled_tangent {n : Fin 3} {h : ℝ → ℝ} {f : V → ℝ} {y v : V}
    (ah : DifferentiableAt ℝ h (y n)) (af : DifferentiableAt ℝ f y) (nz : h (y n)≠0) (hv : v n=0) :
    fderiv ℝ (fun z=>f z/h (z n)) y v=fderiv ℝ f y v/h (y n) := by
  let P := (ContinuousLinearMap.proj n : V →L[ℝ] ℝ)
  have d : HasFDerivAt (fun z : V=>(h (z n))⁻¹) ((-(deriv h (y n))/(h (y n))^2) • P) y := by
    convert (ah.hasDerivAt.inv nz).comp_hasFDerivAt y P.hasFDerivAt using 1
  simp only [div_eq_mul_inv]
  rw [(af.hasFDerivAt.mul d).fderiv]
  simp [P,ContinuousLinearMap.smul_apply,hv,mul_comm]

/-- The three analytic coordinate functions and their actual differential
on a leaf tangent. The time row is also read on arbitrary displacements. -/
theorem proper_pole_map_jet {n : Fin 3} {T h : ℝ → ℝ} {g : ℝ} {l Z : V → ℝ} {y : V}
    (aT : AnalyticAt ℝ T (y n)) (ah : AnalyticAt ℝ h (y n)) (al : AnalyticAt ℝ l y)
    (az : AnalyticAt ℝ Z y) (ng : g≠0) (nh : h (y n)≠0) (dt : HasDerivAt T (h (y n)) (y n)) :
    let D:=properPoleMap n T h g l Z
    AnalyticAt ℝ D y ∧ (∀ v,fderiv ℝ D y v 0=h (y n)*v n) ∧
      ∀ v : V,v n=0 → fderiv ℝ D y v= ![0,fderiv ℝ l y v/h (y n),fderiv ℝ Z y v/(g*h (y n))] := by
  intro D
  let P := (ContinuousLinearMap.proj n : V →L[ℝ] ℝ)
  have gh : AnalyticAt ℝ (fun t=>g*h t) (y n) := analyticAt_const.mul ah
  have an : AnalyticAt ℝ D y := by
    apply analyticAt_pi_iff.mpr;intro k;fin_cases k
    exact aT.comp (f:=P) (P.analyticAt _)
    exact al.div (ah.comp (f:=P) (P.analyticAt _)) nh
    exact az.div (gh.comp (f:=P) (P.analyticAt _)) (mul_ne_zero ng nh)
  have row (v : V) (i : Fin 3) : fderiv ℝ D y v i=fderiv ℝ (fun z=>D z i) y v := by
    rw [(hasFDerivAt_pi'.mp an.differentiableAt.hasFDerivAt i).fderiv];rfl
  have first (v) : fderiv ℝ D y v 0=h (y n)*v n := by
    rw [row];exact DFunLike.congr_fun (dt.comp_hasFDerivAt y P.hasFDerivAt).fderiv v
  refine ⟨an,first,?_⟩
  intro v hv;funext i;fin_cases i
  · change fderiv ℝ D y v 0=0
    rw [first,hv,mul_zero]
  · rw [row];exact pole_scaled_tangent ah.differentiableAt al.differentiableAt nh hv
  · rw [row];exact pole_scaled_tangent (h:=fun t=>g*h t) gh.differentiableAt az.differentiableAt (mul_ne_zero ng nh) hv

/-- Signed orthogonality of the normalized lapse and its companion.
The area multiplier is nonzero even for a Lorentz leaf. -/
theorem proper_pole_coframe_algebra {a b A B h g e f : ℝ}
    (na : a≠0) (nb : b≠0) (nh : h≠0) (ng : g≠0) (se : e^2=1) (sf : f^2=1)
    (norm : a*A^2+b*B^2=e*h^2) (weight : a*b=e*f*g^2) (u v : ℝ) :
    u^2/a+v^2/b=e*((A*u+B*v)/h)^2+f*((-b*B*u+a*A*v)/(g*h))^2 ∧
      ((A/h)*(a*A/(g*h))-(B/h)*(-b*B/(g*h)))=e/g := by
  have N : a*A^2+b*B^2≠0 := norm.trans_ne (mul_ne_zero (by intro z;rw [z] at se;norm_num at se) (pow_ne_zero 2 nh))
  have H : h^2=e*(a*A^2+b*B^2) := by rw [norm];linear_combination -(h^2)*se
  have G : g^2=e*f*(a*b) := by rw [weight];rw [show e*f*(e*f*g^2)=e^2*f^2*g^2 by ring,se,sf];ring
  constructor
  · apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero na nb) (mul_ne_zero (pow_ne_zero 2 ng) (pow_ne_zero 2 nh))))
    calc
      _ = (b*u^2+a*v^2)*g^2*h^2 := by field_simp [na,nb];ring
      _ = a*b*(e*g^2*(A*u+B*v)^2+f*(-b*B*u+a*A*v)^2) := by
        rw [H,G]
        rcases sq_eq_one_iff.mp se with r|r <;> rcases sq_eq_one_iff.mp sf with s|s <;> rw [r,s] <;> ring
      _ = _ := by field_simp [ng,nh];ring
  · apply (mul_left_cancel₀ (mul_ne_zero ng (pow_ne_zero 2 nh)))
    calc
      _ = a*A^2+b*B^2 := by field_simp [nh,ng];ring
      _ = e*h^2 := norm
      _ = _ := by field_simp [ng];ring

/-- The two unscaled spatial readings have trivial joint kernel whenever
the signed norm of the lapse gradient is nonzero. -/
theorem proper_pole_rows_injective {a b A B u v : ℝ} (nz : a*A^2+b*B^2≠0)
    (first : A*u+B*v=0) (second : -b*B*u+a*A*v=0) : u=0 ∧ v=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*A^2+b*B^2)*u=0 by linear_combination a*A*first-B*second)).resolve_left nz
  · apply (mul_eq_zero.mp (show (a*A^2+b*B^2)*v=0 by linear_combination b*B*first+A*second)).resolve_left nz
end
end Ericksen.OneTwist
