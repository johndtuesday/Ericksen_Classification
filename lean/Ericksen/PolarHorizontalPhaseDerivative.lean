import Ericksen.PolarCartesianPhaseRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent

/-- The two transverse components of the actual relative time covector
at Cartesian horizontal coordinates w in the plane of signed height h. -/
def poleHorizontalPhase (F : V→V) (Y D : Generator 1) (h : ℝ) (w : P) : P :=
  fun i=>poleCartesianPhase F Y D (![0,0,h]+sliceMap w) (basisVector i)

/-- Where both physical velocities are nonzero a twice differentiable
placement has a differentiable horizontal phase in Cartesian coordinates. -/
theorem pole_horizontal_phase_differentiable (F : V→V) (Y D : Generator 1) (h : ℝ) (w : P)
    (reg : ContDiffAt ℝ 2 F (![0,0,h]+sliceMap w))
    (u : Y.field (![0,0,h]+sliceMap w)≠0) (v : D.field (F (![0,0,h]+sliceMap w))≠0) :
    DifferentiableAt ℝ (poleHorizontalPhase F Y D h) w := by
  let X:=fun s : P=>(![0,0,h]:V)+sliceMap s
  have dx : DifferentiableAt ℝ X w:=(differentiableAt_const _).add sliceMap.differentiableAt
  let a:=Y.field ∘ X;let b:=D.field ∘ F ∘ X
  have da : DifferentiableAt ℝ a w:=(similarity_field_derivative _ _).differentiableAt.comp w dx
  have db : DifferentiableAt ℝ b w:=(similarity_field_derivative _ _).differentiableAt.comp w ((reg.differentiableAt (by decide)).comp w dx)
  have dj : DifferentiableAt ℝ (fderiv ℝ F ∘ X) w:=((reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).comp w dx
  have dotd {A B : P→V} (af : DifferentiableAt ℝ A w) (bf : DifferentiableAt ℝ B w) :
      DifferentiableAt ℝ (fun z=>dot (A z) (B z)) w:=by
    apply DifferentiableAt.sum;intro i _;exact (differentiableAt_pi.mp af i).mul (differentiableAt_pi.mp bf i)
  apply differentiableAt_pi.mpr;intro i
  let m:=sliceMap (basisVector i)
  have col : DifferentiableAt ℝ (fun z=>fderiv ℝ F (X z) m) w:=dj.clm_apply (differentiableAt_const m)
  simp only [poleHorizontalPhase,poleCartesianPhase,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,pole_velocity_form_apply]
  change DifferentiableAt ℝ (fun z=>dot (b z) (fderiv ℝ F (X z) m)/dot (b z) (b z)-dot (a z) m/dot (a z) (a z)) w
  have nv : dot (b w) (b w)≠0:=fun eq=>v (dotProduct_self_eq_zero.mp eq)
  have nu : dot (a w) (a w)≠0:=fun eq=>u (dotProduct_self_eq_zero.mp eq)
  have target := (dotd (A:=b) (B:=fun z=>fderiv ℝ F (X z) m) db col).mul ((dotd db db).inv nv)
  have source := (dotd (A:=a) (B:=fun _=>m) da (differentiableAt_const m)).mul ((dotd da da).inv nu)
  simpa only [div_eq_mul_inv] using target.sub source

/-- Near a lifted parameter, the moving developed Cartesian components
are those of the single physical chart evaluated on its actual Cartesian
slice. This germ agreement permits differentiation in either coordinate system. -/
theorem pole_zoom_cartesian_germ {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) {δ : ℝ}
    (pd : 0<δ) (h : ℝ) (k : ℤ) (p : P) :
    let lab:=fun x=>poleZoomLabel δ h k (sliceMap x)
    let F:=placed (g.frame (lab p)).chart
    (fun x=>poleDevelopedCartesian g (lab x)) =ᶠ[𝓝 p]
      fun x=>poleHorizontalPhase F (polarRulerGenerator c.material U) c.spatial h (δ • planar 1 0 x) := by
  intro lab F
  have ct : Continuous lab:=(pole_zoom_label_continuous ..).comp sliceMap.continuous
  filter_upwards [ct.continuousAt.eventually (g.coherent (lab p))] with x hx
  have arg : (![0,0,h]:V)+sliceMap (δ • planar 1 0 x)=tubeLogPosition (lab x):=by
    rw [map_smul];exact (pole_section_restored pd h k x).symm
  funext i;simp only [poleHorizontalPhase,arg,poleDevelopedCartesian,poleCartesianPhase,hx.self_of_nhds,hx.fderiv_eq (𝕜:=ℝ)];rfl

/-- At log radius zero the two polar derivative columns are an orthonormal
Cartesian pair. A bound on the derivative in normalized log coordinates
gives a scale-independent bound in actual horizontal coordinates. -/
theorem pole_cartesian_derivative_bound (f : P→P) {δ : ℝ} (pd : 0<δ) (θ : ℝ) (H : ℝ)
    (df : DifferentiableAt ℝ f (δ • planar 1 0 (![0,θ]:P)))
    (bd : ‖fderiv ℝ (fun z=>δ⁻¹ • f (δ • planar 1 0 z)) (![0,θ]:P)‖≤H) :
    ‖fderiv ℝ f (δ • planar 1 0 (![0,θ]:P))‖≤4*H := by
  let x : P:=![0,θ]
  let A:=fderiv ℝ f (δ • planar 1 0 x)
  let B:=fderiv ℝ (fun z=>δ⁻¹ • f (δ • planar 1 0 z)) x
  have pb : 0≤H:=(norm_nonneg B).trans bd
  have j:=(df.hasFDerivAt.comp x ((Ericksen.Phase.planar_deriv 1 0 x).1.hasFDerivAt.const_smul δ)).const_smul δ⁻¹
  have act (i : Fin 2) : B (basisVector i)=A (planarColumn 1 0 x i):=by
    change fderiv ℝ _ x _=_
    rw [show fderiv ℝ (fun z=>δ⁻¹ • f (δ • planar 1 0 z)) x=_ from j.fderiv]
    simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_smul,smul_smul,inv_mul_cancel₀ pd.ne',one_smul]
    change A (dir (basisVector i) (planar 1 0) x)=_
    rw [(Ericksen.Phase.planar_deriv 1 0 x).2];simp [x]
  have col (i : Fin 2) : ‖A (planarColumn 1 0 x i)‖≤H:=by
    rw [←act];exact (B.le_opNorm _).trans (by simpa [basisVector] using mul_le_mul_of_nonneg_left (show ‖(basisVector i : P)‖≤1 from
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k=>by simp [basisVector];split <;> norm_num) (norm_nonneg B) |>.trans (by simpa using bd))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0≤4*H)
  intro u hu
  let v:=Real.cos θ*u 0+Real.sin θ*u 1
  let w:= -(Real.sin θ)*u 0+Real.cos θ*u 1
  have decomp : u=v • planarColumn 1 0 x 0+w • planarColumn 1 0 x 1:=by
    ext i;fin_cases i <;> simp [v,w,x,planarColumn,basisVector] <;>
      first | linear_combination -(u 0)*Real.sin_sq_add_cos_sq θ | linear_combination -(u 1)*Real.sin_sq_add_cos_sq θ
  have um (i : Fin 2) : |u i|≤1:=by simpa [Real.norm_eq_abs,hu] using norm_le_pi_norm u i
  have c : |Real.cos θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have s : |Real.sin θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have term {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) : |a*b|≤1:=by rw [abs_mul];exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have vv : |v|≤2:=(abs_add_le ..).trans (by linarith [term c (um 0),term s (um 1)])
  have ns : |-(Real.sin θ)|≤1:=by simpa using s
  have ww : |w|≤2:=(abs_add_le ..).trans (by linarith [term ns (um 0),term c (um 1)])
  change ‖A u‖≤4*H
  conv_lhs => rw [decomp,map_add,map_smul,map_smul]
  apply (norm_add_le ..).trans;rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul vv (col 0) (norm_nonneg _) (by norm_num : (0:ℝ)≤2),
    mul_le_mul ww (col 1) (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]

end
end Ericksen.Plane.Dilation
