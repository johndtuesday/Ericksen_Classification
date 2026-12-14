import Ericksen.ProperLeafRadical
namespace Ericksen.OneTwist
open Filter Topology
noncomputable section

/-- The homogeneous extension of a slope profile to the positive x half-plane. -/
def properDegreeZero (f : ℝ → ℝ) (x z : ℝ) := f (z/x)

/-- First radial and vertical derivatives of a zero-degree entry at every
nonzero radius. The profiles may be defined on a local slope interval. -/
theorem proper_degree_zero_jets {f : ℝ → ℝ} {x z : ℝ} (nx : x≠0)
    (df : DifferentiableAt ℝ f (z/x)) :
    HasDerivAt (fun h=>properDegreeZero f h z) (deriv f (z/x)*(-z/x^2)) x ∧
    HasDerivAt (properDegreeZero f x) (deriv f (z/x)/x) z := by
  constructor
  · convert df.hasDerivAt.comp x ((hasDerivAt_const x z).div (hasDerivAt_id x) nx) using 1
    simp
  · convert df.hasDerivAt.comp z ((hasDerivAt_id z).div_const x) using 1
    simp [div_eq_mul_inv]

/-- The second variation at radius one in terms of actual Cartesian
partial derivatives of a degree-zero field. The mixed entry is x after z. -/
theorem proper_degree_zero_hessian {f : ℝ → ℝ} {z : ℝ}
    (smooth : ∀ᶠ t in nhds z,DifferentiableAt ℝ f t) (df' : DifferentiableAt ℝ (deriv f) z) :
    deriv (fun w=>deriv (properDegreeZero f 1) w) z=deriv (deriv f) z ∧
    deriv (fun h=>deriv (properDegreeZero f h) z) 1= -z*deriv (deriv f) z-deriv f z ∧
    deriv (fun h=>deriv (fun v=>properDegreeZero f v z) h) 1=
      z^2*deriv (deriv f) z+2*z*deriv f z := by
  have proj : HasDerivAt (fun h : ℝ=>z/h) (-z) 1 := by
    convert (hasDerivAt_const 1 z).div (hasDerivAt_id 1) one_ne_zero using 1
    simp
  have half : ∀ᶠ h in nhds (1:ℝ),h≠0 := continuousAt_id.eventually_ne one_ne_zero
  have map : Filter.Tendsto (fun h : ℝ=>z/h) (nhds 1) (nhds z) := by simpa using proj.continuousAt.tendsto
  have dz : HasDerivAt (fun h : ℝ=>deriv f (z/h)) (deriv (deriv f) z*(-z)) 1 := by
    have point : HasDerivAt (deriv f) (deriv (deriv f) z) (z/1) := by simpa using df'.hasDerivAt
    exact point.comp 1 proj
  have common := half.and (map.eventually smooth)
  have vertical : (fun h=>deriv (properDegreeZero f h) z) =ᶠ[nhds 1] fun h=>deriv f (z/h)/h :=
    common.mono fun _ h=>(proper_degree_zero_jets h.1 h.2).2.deriv
  have radial : (fun h=>deriv (fun v=>properDegreeZero f v z) h) =ᶠ[nhds 1] fun h=>deriv f (z/h)*(-z/h^2) :=
    common.mono fun _ h=>(proper_degree_zero_jets h.1 h.2).1.deriv
  have coeff : HasDerivAt (fun h : ℝ=> -z/h^2) (2*z) 1 := by
    convert (hasDerivAt_const 1 (-z)).div ((hasDerivAt_id 1).pow 2) (by norm_num) using 1
    simp
    ring
  have unit : properDegreeZero f 1=f := by funext t;simp [properDegreeZero]
  refine ⟨by rw [unit],?_,?_⟩
  · rw [vertical.deriv_eq]
    have eq:=(dz.div (hasDerivAt_id 1) one_ne_zero).deriv
    simp only [id_eq] at eq
    rw [eq]
    simp
    ring
  · rw [radial.deriv_eq,(dz.mul coeff).deriv]
    simp
    ring

/-- The normalized linearized lowered sectional numerator at radius one.
Its three terms are the actual zz, xz, and xx second partials, respectively. -/
def properLeafCurvature (P R U : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(deriv (fun w=>deriv (properDegreeZero P 1) w) z-
    2*deriv (fun h=>deriv (properDegreeZero R h) z) 1+
    deriv (fun h=>deriv (fun v=>properDegreeZero U v z) h) 1)/2

/-- The physical curvature reading in homogeneous coordinates gives (N8)
for the contraction of the first pencil variation with q=(1,z). -/
theorem proper_leaf_curvature_contraction {P R U : ℝ → ℝ} {z value : ℝ}
    (smooth : ∀ᶠ t in nhds z,DifferentiableAt ℝ P t ∧ DifferentiableAt ℝ R t ∧ DifferentiableAt ℝ U t)
    (dp : DifferentiableAt ℝ (deriv P) z) (dr : DifferentiableAt ℝ (deriv R) z)
    (du : DifferentiableAt ℝ (deriv U) z) (curvature : properLeafCurvature P R U z=value) :
    HasDerivAt (fun t=>deriv P t+2*t*deriv R t+t^2*deriv U t) (-2*value) z := by
  have jp:=proper_degree_zero_hessian (smooth.mono fun _ h=>h.1) dp
  have jr:=proper_degree_zero_hessian (smooth.mono fun _ h=>h.2.1) dr
  have ju:=proper_degree_zero_hessian (smooth.mono fun _ h=>h.2.2) du
  unfold properLeafCurvature at curvature
  rw [jp.1,jr.2.1,ju.2.2] at curvature
  convert (dp.hasDerivAt.add (((hasDerivAt_id z).const_mul 2).mul dr.hasDerivAt)).add
    (((hasDerivAt_id z).pow 2).mul du.hasDerivAt) using 1
  dsimp
  linear_combination 2*curvature
end
end Ericksen.OneTwist
