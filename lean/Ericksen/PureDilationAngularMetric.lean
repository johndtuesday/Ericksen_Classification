import Ericksen.FullyTwistingSimilarityLine

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- A matched pair of pure dilations yields the centered Euler identity in the real neighborhood of the original material mark. -/
theorem pure_dilation_euler_germ {d : V} (f : BasedFrame d) {a : ℝ} (na : a≠0) (D E : Generator a)
    (sd : D.spin=0) (se : E.spin=0)
    (match_ : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x)) :
    ∃ p q : V,D.field p=0 ∧ E.field q=0 ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (x-p)=placed f.chart x-q := by
  obtain ⟨p,p0,_,dp⟩ := D.unique_center na
  obtain ⟨q,q0,_,eq⟩ := E.unique_center na
  have fm {g : Generator a} {p : V} (s : g.spin=0) (law : ∀ y,g.field (p+y)=a • y+g.rotation y) (x : V) :
      g.field x=a • (x-p) := by simpa [g.rotation_eq_cross,s,add_sub_cancel] using law (x-p)
  refine ⟨p,q,p0,q0,?_⟩;filter_upwards [match_] with x h
  rw [fm sd dp,fm se eq,map_smul] at h
  exact (smul_right_injective _ na) h

/-- Integrating a local centered Euler identity on the ray through the mark gives positive homogeneity as a germ at scale one. -/
theorem centered_euler_ray {F : V → V} {p q x : V}
    (smooth : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y)
    (euler : ∀ᶠ y in 𝓝 x,fderiv ℝ F y (y-p)=F y-q) :
    ∀ᶠ t : ℝ in 𝓝 1,F (p+t • (x-p))=q+t • (F x-q) := by
  let line := fun t : ℝ=>p+t • (x-p)
  let g := fun t : ℝ=>t⁻¹ • (F (line t)-q)
  have dl (t : ℝ) : HasDerivAt line (x-p) t := by simpa [line] using ((hasDerivAt_id t).smul_const (x-p)).const_add p
  have base : line 1=x := by simp [line]
  have tend : Tendsto line (𝓝 1) (𝓝 x) := base ▸ (dl 1).continuousAt.tendsto
  have der : ∀ᶠ t : ℝ in 𝓝 1,HasDerivAt g 0 t ∧ t≠0 := by
    filter_upwards [tend.eventually smooth,tend.eventually euler,(isOpen_ne.mem_nhds (by norm_num : (1:ℝ)≠0))] with t sm law nz
    have u := (sm.hasFDerivAt.comp_hasDerivAt t (dl t)).sub_const q
    have fg := ((hasDerivAt_inv nz).smul u)
    have v : F (line t)-q=t • fderiv ℝ F (line t) (x-p) := by
      rw [←law,show line t-p=t • (x-p) by simp [line],map_smul]
    refine ⟨?_,nz⟩
    change HasDerivAt g _ t at fg
    convert fg using 1
    simp only [Function.comp_apply];rw [v,smul_smul,←add_smul]
    rw [show t⁻¹+ -(t^2)⁻¹*t=0 by field_simp [nz];ring,zero_smul]
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp der
  let I := Metric.ball (1:ℝ) r
  have at1 : (1:ℝ)∈I := Metric.mem_ball_self hr
  have eq : Set.EqOn g (fun _=>g 1) I := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (1:ℝ) r).isPreconnected
    (fun t ht=>(ball ht).1.differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun t ht=>by rw [(ball ht).1.deriv,deriv_const]) at1 rfl
  filter_upwards [Metric.ball_mem_nhds (1:ℝ) hr] with t ht
  have h := congrArg (fun v : V=>t • v) (eq ht)
  change t • (t⁻¹ • (F (line t)-q))=t • ((1:ℝ)⁻¹ • (F (line 1)-q)) at h
  rw [base,smul_smul,mul_inv_cancel₀ (ball ht).2,one_smul,inv_one,one_smul] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm ..)

/-- Physical Gram matrix in a unit spherical frame with angular gradient (s,0); s is the signed derivative of the squared radius ratio. -/
def pureDilationGram (u s A M D : ℝ) : Mat := !![u,s/2,0;s/2,u*A+s^2/(4*u),u*M;0,u*M,u*D]

/-- The radial and two adapted angular columns of a homogeneous placement give exactly the symmetric Gram used for the norm and angular shape. -/
theorem homogeneous_polar_gram {u : ℝ} (hu : 0<u) (s : ℝ) (e m n : V)
    (unit : dotProduct e e=1) (em : dotProduct e m=0) (en : dotProduct e n=0) :
    let R := Real.sqrt u
    let L : Mat := ![R • e,(s/(2*R)) • e+R • m,R • n]
    L*L.transpose=pureDilationGram u s (dotProduct m m) (dotProduct m n) (dotProduct n n) := by
  intro R L
  have sq : R^2=u := Real.sq_sqrt hu.le
  have nr : R≠0 := (Real.sqrt_pos.mpr hu).ne'
  have me := (dotProduct_comm m e).trans em
  have ne := (dotProduct_comm n e).trans en
  have nm := dotProduct_comm n m
  have prod (i j : Fin 3) : (L*L.transpose) i j=dotProduct (L i) (L j) := rfl
  ext i j;rw [prod];fin_cases i <;> fin_cases j <;>
    simp [L,pureDilationGram,smul_dotProduct,dotProduct_smul,dotProduct_add,add_dotProduct,smul_eq_mul,unit,em,en,me,ne,nm]
  all_goals try rw [←sq]
  all_goals try field_simp [nr]
  all_goals ring

/-- Incompressibility and the two traces reconstruct the diagonal angular coefficients and the square of the off-diagonal coefficient on the regular spherical locus in I.1.2. -/
theorem legendre_angular_reconstruction {u s A M D I₁ I₂ : ℝ} (hu : u≠0) (hs : s≠0)
    (vol : (pureDilationGram u s A M D).det=1) (trace : (pureDilationGram u s A M D).trace=I₁)
    (inverseTrace : (pureDilationGram u s A M D).adjugate.trace=I₂) :
    D=1+4*(u^2-I₁*u+I₂-1/u)/s^2 ∧ A=I₁/u-1-s^2/(4*u^2)-D ∧ M^2=A*D-1/u^3 := by
  have hv : u^3*(A*D-M^2)=1 := by
    rw [←vol];simp [pureDilationGram,det_fin_three];field_simp [hu];ring
  simp [pureDilationGram,Matrix.trace,Fin.sum_univ_three,adjugate_fin_three] at trace inverseTrace
  constructor
  · rw [←trace,←inverseTrace]
    linear_combination (norm := (field_simp [hu,hs] <;> ring)) (-4/(u*s^2))*hv
  constructor
  · rw [←trace];field_simp [hu];ring
  · linear_combination (norm := (field_simp [hu] <;> ring)) (-1/u^3)*hv
end
end Ericksen.Plane.CylinderModes
