import Ericksen.DirectorForceSlope
import Mathlib.Analysis.Calculus.Deriv.Abs

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- The component of the similarity velocity along a co-rotating signed director
has weight one. No unit-length constraint is needed for this transport. -/
theorem director_component_weight (Y : Generator 1) {e : V → V} {x : V}
    (de : DifferentiableAt ℝ e x) (moves : Tilt.dir Y.field e x=Y.rotation (e x)) :
    along Y.field (fun y=>dot (e y) (Y.field y)) x=dot (e x) (Y.field x) := by
  rw [Tilt.dot_derivative _ _ _ de (similarity_field_derivative Y x).differentiableAt,moves,
    show Tilt.dir Y.field Y.field x=Y.field x+Y.rotation (Y.field x) by
      simp [Tilt.dir,(similarity_field_derivative Y x).fderiv]]
  change dotProduct _ _+dotProduct _ (_+_)=dotProduct _ _
  rw [dotProduct_add]; have sk:=Y.skew (e x) (Y.field x)
  change dotProduct _ _ + dotProduct _ _=0 at sk
  linarith only [sk]

/-- At every alignment, including zero helicity, (2k−1)h vanishes.
The only field equations are local projector balance and co-rotation. -/
theorem director_alignment_resonance (Y : Generator 1) {e : V → V} {x : V} (K : ℝ)
    (reg : ContDiffAt ℝ 2 e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (potential : ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) (aligned : Y.field x=K • e x) :
    (2*dot (divergence (Tilt.tensor e e) x) (Y.field x)-1)*directorHelicity e x=0 := by
  by_cases zero : directorHelicity e x=0
  · rw [zero,mul_zero]
  · rw [director_aligned_half_slope Y e x K (reg.differentiableAt (by decide)) unit aligned
      (director_own_line reg unit potential) (director_similarity_helicity Y reg moves) zero]; ring

/-- Derivative of the positive normalizing factor on either component of nonzero helicity. -/
theorem sqrt_abs_helicity_derivative (u : ℝ) (nz : u≠0) :
    HasDerivAt (fun s : ℝ=>Real.sqrt |s|) (Real.sqrt |u|/(2*u)) u := by
  have pos := abs_pos.mpr nz
  have sq := Real.sq_sqrt pos.le
  have root := (Real.sqrt_pos.mpr pos).ne'
  rcases lt_or_gt_of_ne nz with hn | hp
  · apply ((Real.hasDerivAt_sqrt pos.ne').comp u (hasDerivAt_abs_neg hn)).congr_deriv
    simp only [mul_neg_one];field_simp [root,nz]; nlinarith only [sq,abs_of_neg hn]
  · apply ((Real.hasDerivAt_sqrt pos.ne').comp u (hasDerivAt_abs_pos hp)).congr_deriv
    simp only [mul_one];field_simp [root,nz]; nlinarith only [sq,abs_of_pos hp]

/-- Off the zero set of h, the normalized component has the claimed director
derivative and similarity weight 3/2, for either sign of h. -/
theorem director_normalized_component (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (potential : ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) (nz : directorHelicity e x≠0) :
    let K:=fun y=>dot (e y) (Y.field y)
    let q:=fun y=>Real.sqrt |directorHelicity e y|
    let R:=fun y=>K y/q y
    along e R x=(1+dot (divergence (Tilt.tensor e e) x) (Y.field x))/q x ∧
    along Y.field R x=(3/2)*R x := by
  intro K q R
  let h:=directorHelicity e
  have de:=reg.differentiableAt (by decide)
  have dy:=(similarity_field_derivative Y x).differentiableAt
  have dK : DifferentiableAt ℝ K x:=DifferentiableAt.sum fun i _=>
    (differentiableAt_pi.mp de i).mul (differentiableAt_pi.mp dy i)
  have dh:=(director_helicity_regular reg).differentiableAt le_rfl
  have dq:= (sqrt_abs_helicity_derivative (h x) nz).comp_hasFDerivAt x dh.hasFDerivAt
  have nq : q x ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr nz)).ne'
  have quotient (A : V → V) : along A R x =
      (q x*along A K x-K x*(q x/(2*h x)*along A h x))/(q x)^2 := by
    have qi := (hasDerivAt_inv nq).comp_hasFDerivAt x dq
    rw [show R=(fun y=>K y*(q y)⁻¹) by funext y; exact div_eq_mul_inv ..,
      Tilt.along_product (f:=K) (g:=fun y=>(q y)⁻¹) A dK qi.differentiableAt]
    have derivative : fderiv ℝ (fun y=>(q y)⁻¹) x = _ := qi.fderiv
    simp only [along,derivative,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change K x * (-((q x)^2)⁻¹ * (q x/(2*h x) * _)) + (q x)⁻¹ * _ = _
    have alg (k b dk db : ℝ) (nb : b≠0) :
        k * (-(b^2)⁻¹ * db) + b⁻¹ * dk = (b*dk-k*db)/b^2 := by field_simp [nb];ring
    exact alg _ _ _ _ nq
  have eK := director_similarity_component Y e x de unit.self_of_nhds
  have yK := director_component_weight Y de moves.self_of_nhds
  have eh:=director_own_line reg unit potential
  have yh:=director_similarity_helicity Y reg moves
  change along e K x=1+_-vectorDiv e x*K x at eK
  change along Y.field K x=K x at yK
  change along e h x= -2*vectorDiv e x*h x at eh
  change along Y.field h x= -h x at yh
  change h x ≠ 0 at nz
  constructor
  · rw [quotient,eK,eh];field_simp [nz,nq];ring
  · rw [quotient,yK,yh];dsimp only [R];field_simp [nz,nq];ring

end
end Ericksen.Plane.Dilation
