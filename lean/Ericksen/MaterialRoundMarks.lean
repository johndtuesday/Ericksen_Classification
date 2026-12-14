import Ericksen.MaterialSweepWindows
import Ericksen.CircleKinematics

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility

/-- A Euclidean two-frame and its affine center in material coordinates. -/
structure MaterialRoundPlane where
  origin : V
  u : V
  v : V
  uu : dot u u=1
  vv : dot v v=1
  uv : dot u v=0

/-- Embed complex plane coordinates into the material circle plane. -/
def roundEmbed (P : MaterialRoundPlane) (z : ℂ) : V := P.origin+z.re • P.u+z.im • P.v

/-- The arclength circle of radius R in an orthonormal material plane. -/
def roundParam (P : MaterialRoundPlane) (R s : ℝ) : V := meridianCircle P.origin P.u P.v R 0 s

/-- Trigonometric coordinates in a Euclidean material two-frame preserve
the scalar product. This also identifies the physical radial and unit tangent axes. -/
theorem round_plane_dot (P : MaterialRoundPlane) (a b h k : ℝ) :
    dot (a • P.u+b • P.v) (h • P.u+k • P.v)=a*h+b*k := by
  have vu : dotProduct P.v P.u=0 := (dotProduct_comm ..).trans P.uv
  change dotProduct _ _=_
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    show dotProduct P.u P.u=1 from P.uu,show dotProduct P.v P.v=1 from P.vv,
    show dotProduct P.u P.v=0 from P.uv,vu]
  ring

/-- Exact shifted arclength jets of the unscaled physical circle. -/
theorem round_param_jets (P : MaterialRoundPlane) {R : ℝ} (pr : 0<R) (t : ℝ) :
    let γ:=fun s=>roundParam P R (t+s)
    ContDiff ℝ 2 γ ∧ deriv γ 0=(-Real.sin (t/R)) • P.u+Real.cos (t/R) • P.v ∧
    deriv (deriv γ) 0=(-1/R) • (Real.cos (t/R) • P.u+Real.sin (t/R) • P.v) := by
  let a := fun s : ℝ=>(t+s)/R
  have da (s : ℝ) : HasDerivAt a (1/R) s := ((hasDerivAt_id s).const_add t).div_const R
  have vel (s : ℝ) : HasDerivAt (fun s=>roundParam P R (t+s))
      ((-Real.sin (a s)) • P.u+Real.cos (a s) • P.v) s := by
    have dx:=(((da s).cos.const_mul R).smul_const P.u).const_add P.origin
    have dy:=((da s).sin.const_mul R).smul_const P.v
    have eq:=dx.add dy
    convert eq using 1
    · funext x; simp [roundParam,meridianCircle,a]
    · congr 1 <;> congr 1 <;> field_simp
      ring
  have acc:=(((da 0).sin.neg.smul_const P.u).add ((da 0).cos.smul_const P.v)).deriv
  dsimp only
  refine ⟨?_,by simpa [a] using (vel 0).deriv,?_⟩
  · have sm : ContDiff ℝ 2 a := (contDiff_const.add contDiff_id).div_const R
    simpa only [roundParam,meridianCircle,zero_add,a] using
      ((contDiff_const.add ((contDiff_const.mul sm.cos).smul contDiff_const)).add
        ((contDiff_const.mul sm.sin).smul contDiff_const) :
        ContDiff ℝ 2 (fun s=>P.origin+(R*Real.cos (a s)) • P.u+(R*Real.sin (a s)) • P.v))
  · rw [funext (fun s=>(vel s).deriv),acc]
    simp only [a,add_zero,smul_add,smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- A round plane normal to its displacement from the sphere center gives an
admissible material circle. The acceleration cap needed is exactly 1/R as
a Euclidean bound (also bounding the Cartesian supremum norm). -/
def materialRoundLoop (c : MaterialCircleBand) (P : MaterialRoundPlane) (R : ℝ) (pr : 0<R)
    (normalU : dot (P.origin-c.sourceCenter) P.u=0) (normalV : dot (P.origin-c.sourceCenter) P.v=0)
    (band : ∀ s,roundParam P R s-c.sourceCenter∈c.band) (cap : 1/R≤c.accelerationBound) : MaterialLoop c where
  point := roundParam P R
  period := 2*Real.pi*R
  positive := by positivity
  periodic := by intro t; simp [roundParam,meridianCircle,add_div,pr.ne',mul_div_cancel_right₀]
  band := band
  regular := fun t=>(round_param_jets P pr t).1.contDiffAt
  unit := by
    intro t; dsimp only; rw [(round_param_jets P pr t).2.1,round_plane_dot]
    nlinarith only [Real.sin_sq_add_cos_sq (t/R)]
  tangent := by
    intro t;rw [(round_param_jets P pr t).2.1]
    have disp : roundParam P R t-c.sourceCenter=(P.origin-c.sourceCenter)+
        ((R*Real.cos (t/R)) • P.u+(R*Real.sin (t/R)) • P.v) := by simp [roundParam,meridianCircle];abel
    rw [disp,show ∀ x y z : V,dot (x+y) z=dot x z+dot y z from fun x y z=>add_dotProduct ..,round_plane_dot]
    have z : dot (P.origin-c.sourceCenter) ((-Real.sin (t/R)) • P.u+Real.cos (t/R) • P.v)=0 := by
      change dotProduct _ _=0
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,show dotProduct (P.origin-c.sourceCenter) P.u=0 from normalU,
        show dotProduct (P.origin-c.sourceCenter) P.v=0 from normalV];simp
    rw [z];ring
  acceleration := by
    intro t
    let w:=Real.cos (t/R) • P.u+Real.sin (t/R) • P.v
    have sq : dot w w=1 := by unfold w;rw [round_plane_dot];nlinarith only [Real.sin_sq_add_cos_sq (t/R)]
    have small : ‖w‖≤1 := norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using sq)
    rw [(round_param_jets P pr t).2.2,norm_smul,neg_div, norm_neg,Real.norm_of_nonneg (one_div_pos.mpr pr).le]
    exact (mul_le_of_le_one_right (one_div_pos.mpr pr).le small).trans cap

end
end Ericksen.Plane.Dilation
