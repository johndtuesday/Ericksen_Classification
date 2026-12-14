import Ericksen.SimpleLevelForces
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Hessian symmetry makes the derivative of the invariant gradient
self-adjoint in Cartesian space. -/
theorem invariant_gradient_symmetric {u : V → ℝ} {x : V} (su : ContDiffAt ℝ 2 u x) (v h : V) :
    dot (fderiv ℝ (invariantGradient u) x v) h=dot (fderiv ℝ (invariantGradient u) x h) v := by
  have d:= (su.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have dg : DifferentiableAt ℝ (invariantGradient u) x:=differentiableAt_pi.mpr fun i=>(normal_pd_regular (k:=1) su i).differentiableAt (by decide)
  have col (v : V) (i : Fin 3) : fderiv ℝ (invariantGradient u) x v i=fderiv ℝ (fderiv ℝ u) x v (basisVector i) := by
    have eq:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp dg.hasFDerivAt i).fderiv) v
    change fderiv ℝ (pd i u) x v=fderiv ℝ (invariantGradient u) x v i at eq
    rw [←eq];unfold pd; rw [fderiv_clm_apply d (differentiableAt_const _)];simp
  have pair (a b : V) : dot (fderiv ℝ (invariantGradient u) x a) b=fderiv ℝ (fderiv ℝ u) x a b := by
    conv_rhs => arg 2;rw [←basis_sum b]
    simp [dot,col,map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [pair,pair];exact su.isSymmSndFDerivAt (by simp [minSmoothness]) _ _

/-- At a regular level with straight unit normal, every tangential
derivative of the measured gradient speed vanishes. This is the local
differential step of the isoparametric argument in B.2. -/
theorem simple_normal_speed_tangent {u G : V → ℝ} {n : V → V} {x : V}
    (su : ContDiffAt ℝ 2 u x) (dG : DifferentiableAt ℝ G x) (dn : DifferentiableAt ℝ n x)
    (meas : ∀ᶠ y in 𝓝 x,invariantGradient u y=G y • n y ∧ dot (n y) (n y)=1)
    (straight : fderiv ℝ n x (n x)=0) (v : V) (tv : dot (n x) v=0) : fderiv ℝ G x v=0 := by
  have g : invariantGradient u =ᶠ[𝓝 x] fun y=>G y • n y := meas.mono fun _ h=>h.1
  have unit : (fun y=>dot (n y) (n y)) =ᶠ[𝓝 x] fun _=>(1:ℝ) := meas.mono fun _ h=>h.2
  have e := DFunLike.congr_fun (unit.fderiv_eq (𝕜:=ℝ)) v
  have dotd := Ericksen.Tilt.dot_derivative (fun _=>v) n n dn dn
  change fderiv ℝ (fun y=>dot (n y) (n y)) x v=dot (fderiv ℝ n x v) (n x)+dot (n x) (fderiv ℝ n x v) at dotd
  rw [show dot (n x) (fderiv ℝ n x v)=dot (fderiv ℝ n x v) (n x) by simp only [dot,mul_comm]] at dotd
  rw [fderiv_const] at e;change _=0 at e
  have normal : dot (fderiv ℝ n x v) (n x)=0 := by linarith only [dotd,e]
  have dg (w : V) : fderiv ℝ (invariantGradient u) x w=G x • fderiv ℝ n x w+fderiv ℝ G x w • n x := by
    rw [g.fderiv_eq (𝕜:=ℝ),(dG.hasFDerivAt.smul dn.hasFDerivAt).fderiv];rfl
  have sym:=invariant_gradient_symmetric su v (n x)
  rw [dg,dg,straight,smul_zero,zero_add] at sym
  change dotProduct (_+_) _=dotProduct (_ • _) _ at sym
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,show dotProduct (fderiv ℝ n x v) (n x)=0 from normal,
    show dotProduct (n x) (n x)=1 from unit.self_of_nhds,show dotProduct (n x) v=0 from tv,mul_zero,mul_one,zero_add] at sym
  exact sym
end
end Ericksen.Variable
