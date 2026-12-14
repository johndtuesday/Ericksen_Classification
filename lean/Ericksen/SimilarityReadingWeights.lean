import Ericksen.SimilarityDirectorRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Two weight-minus-one fields have a bracket of weight minus two under Lie transport. -/
theorem similarity_bracket_weight {k : ℝ} (t : Generator k) (E F : V → V) (x : V)
    (he : ContDiffAt ℝ 2 E x) (hf : ContDiffAt ℝ 2 F x)
    (pe : bracket E t.field =ᶠ[𝓝 x] k • E) (pf : bracket F t.field =ᶠ[𝓝 x] k • F) :
    bracket t.field (bracket E F) x=(-2*k) • bracket E F x := by
  have sm : ContDiffAt ℝ 2 t.field x:=
    ((k • ContinuousLinearMap.id ℝ V+t.rotation).contDiff.add (contDiff_const (c:=t.translation))).contDiffAt
  have flip (A : V → V) (p : bracket A t.field =ᶠ[𝓝 x] k • A) :
      bracket t.field A =ᶠ[𝓝 x] (-k) • A := by
    filter_upwards [p] with y h
    change _-_ = k • A y at h
    change _-_ = (-k) • A y
    rw [neg_smul,←h,neg_sub]
  have ea:=flip E pe
  have fa:=flip F pf
  have jac:=VectorField.leibniz_identity_lieBracket (by norm_num [minSmoothness] : minSmoothness ℝ 2 ≤ 2) sm he hf
  change bracket t.field (bracket E F) x=bracket (bracket t.field E) F x+bracket E (bracket t.field F) x at jac
  rw [jac]
  change fderiv ℝ F x (bracket t.field E x)-fderiv ℝ (bracket t.field E) x (F x)+
    (fderiv ℝ (bracket t.field F) x (E x)-fderiv ℝ E x (bracket t.field F x))=
    (-2*k) • (fderiv ℝ F x (E x)-fderiv ℝ E x (F x))
  rw [ea.self_of_nhds,fa.self_of_nhds,ea.fderiv_eq,fa.fderiv_eq,
    fderiv_const_smul' (he.differentiableAt (by decide)),fderiv_const_smul' (hf.differentiableAt (by decide))]
  simp only [Pi.smul_apply,map_smul,ContinuousLinearMap.smul_apply,neg_smul,smul_sub]
  ext j
  simp only [map_neg,map_smul,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A scalar product of a bracket and a signed director has weight one.
The two skew derivative terms cancel in the actual Cartesian metric. -/
theorem similarity_bracket_dot {k : ℝ} (t : Generator k) (X E : V → V) (x : V)
    (dx : DifferentiableAt ℝ X x) (de : DifferentiableAt ℝ E x)
    (bx : bracket t.field X x=(-2*k) • X x) (be : bracket E t.field x=k • E x) :
    along t.field (fun y=>dot (X y) (E y)) x= -k*dot (X x) (E x) := by
  have tx : fderiv ℝ X x (t.field x)=(-k) • X x+t.rotation (X x) := by
    unfold bracket at bx
    rw [(similarity_field_derivative t x).fderiv] at bx
    change _-(k • X x+t.rotation (X x))=_ at bx
    linear_combination (norm := module) bx
  have te : fderiv ℝ E x (t.field x)=t.rotation (E x) := by
    unfold bracket at be
    rw [(similarity_field_derivative t x).fderiv] at be
    change k • E x+_ -_= _ at be
    linear_combination (norm := module) -be
  have eval (A : V → V) (dA : DifferentiableAt ℝ A x) (i : Fin 3) :
      along t.field (fun z=>A z i) x=fderiv ℝ A x (t.field x) i :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp dA.hasFDerivAt i).fderiv) _
  have m:=dot_derivative (fun a z=>X z a) (fun a z=>E z a) t.field x
    (differentiableAt_pi.mp dx) (differentiableAt_pi.mp de)
  change along t.field (fun z=>∑ a,X z a*E z a) x=_
  rw [m]
  simp only [eval X dx,eval E de,tx,te,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  have ort:=t.skew (X x) (E x)
  unfold dot at ort ⊢
  linarith only [ort]

/-- One principal differentiation increases a scalar reading's weight by one. -/
theorem similarity_directional_weight {k : ℝ} (t : Generator k) (E : V → V) (h : V → ℝ)
    (x : V) (m : ℝ) (sm : ContDiffAt ℝ 2 h x) (reg : DifferentiableAt ℝ E x)
    (weightLaw : along t.field h =ᶠ[𝓝 x] fun y=>-(m*k)*h y) (comm : bracket E t.field x=k • E x) :
    along t.field (along E h) x= -((m+1)*k)*along E h x := by
  have eq:=commutes_on_scalar E t.field h x sm reg (similarity_field_derivative t x).differentiableAt
  rw [comm,map_smul] at eq
  change along E (along t.field h) x - _= k * along E h x at eq
  have calcE : along E (along t.field h) x= -(m*k)*along E h x := by
    simp only [along,weightLaw.fderiv_eq,fderiv_const_mul (sm.differentiableAt (by decide)),
      ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [calcE] at eq;linear_combination -eq

end
end Ericksen.Plane.Dilation
