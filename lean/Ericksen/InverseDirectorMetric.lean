import Ericksen.DirectorProjectorForce
import Ericksen.MeasuredVariableShapes
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Composition of two axial tensors about the same director, retaining
the director length explicitly. -/
theorem axial_tensor_product (a b c d : ℝ) (m : V) :
    axialTensor a b m * axialTensor c d m = axialTensor (a*c) (a*d+b*c+b*d*dot m m) m := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,axialTensor,Fin.sum_univ_three,dot] <;> ring

/-- The bilinear form represented by an axial tensor, evaluated on any
two actual Cartesian vectors. -/
theorem axial_tensor_pair (a b : ℝ) (m v h : V) :
    dot v ((axialTensor a b m).mulVec h)=a*dot v h+b*dot m v*dot m h := by
  simp [Matrix.mulVec,axialTensor,dotProduct,dot,Fin.sum_univ_three];ring

/-- The measured spatial strain with repeated eigenvalue u gives the
reference metric of the actual inverse placement, including off-diagonal tests. -/
theorem physical_inverse_director_metric (c : Chart) {y : V} (hy : y∈c.target)
    {u : ℝ} (pu : u≠0) {m : V} (unit : dot m m=1)
    (strain : spatialB c y=axialTensor u (u⁻¹^2-u) m) (v h : V) :
    dot (fderiv ℝ (inverseCoord c) y v) (fderiv ℝ (inverseCoord c) y h)=
      u⁻¹*dot v h + (u^2-u⁻¹)*dot m v*dot m h := by
  let J:=jac (inverseCoord c) y
  let F:=jac (placed c) (inverseCoord c y)
  let M:=axialTensor u⁻¹ (u^2-u⁻¹) m
  have inv : F*J=1 := chart_forward_inverse_matrix c hy
  have inv' := mul_eq_one_comm.mp inv
  have known : F*F.transpose=axialTensor u (u⁻¹^2-u) m := strain
  have left : F*F.transpose*M=1 := by
    rw [known]; unfold M;rw [axial_tensor_product,unit]
    have s : u*(u^2-u⁻¹)+(u⁻¹^2-u)*u⁻¹+(u⁻¹^2-u)*(u^2-u⁻¹)*1=0 := by field_simp [pu];ring
    rw [s,mul_inv_cancel₀ pu];ext i j;by_cases h : i=j <;> simp [axialTensor,Matrix.one_apply,h]
  have iden : J.transpose*J*(F*F.transpose)=1 := by
    calc
      _=J.transpose*(J*F)*F.transpose := by simp [Matrix.mul_assoc]
      _=1 := by rw [inv',mul_one,←transpose_mul,inv,transpose_one]
  have eq : J.transpose*J=M := by calc
    _=(J.transpose*J)*(F*F.transpose*M) := by rw [left,mul_one]
    _=M := by rw [←Matrix.mul_assoc,iden,one_mul]
  rw [←mat_action,←mat_action,←axial_tensor_pair]
  change dotProduct (J.mulVec v) (J.mulVec h)=dotProduct v (M.mulVec h)
  rw [dotProduct_comm (J.mulVec v) (J.mulVec h),dotProduct_mulVec,←mulVec_transpose,Matrix.mulVec_mulVec,eq,dotProduct_comm]

/-- Both sets of five actual Gram entries on the same flow chart, with
Y equal to the composition of the inverse placement and X. The scalar
fields are measured from X and the invariant gradient. -/
theorem physical_adapted_grams {X f m : V → V} {u : V → ℝ} {z : V}
    (smooth : ∀ᶠ t in 𝓝 z,DifferentiableAt ℝ X t ∧ DifferentiableAt ℝ f (X t))
    (cols : ∀ᶠ t in 𝓝 z,u (X t)=t 2 ∧ pd 0 X t=m (X t) ∧ pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t)))
    (law : ∀ᶠ t in 𝓝 z,dot (m (X t)) (m (X t))=1 ∧ dot (m (X t)) (invariantGradient u (X t))=0 ∧
      ∀ v h,dot (fderiv ℝ f (X t) v) (fderiv ℝ f (X t) h)=
      (u (X t))⁻¹*dot v h+((u (X t))^2-(u (X t))⁻¹)*dot (m (X t)) v*dot (m (X t)) h) :
    let G:=fun t=>Real.sqrt (dot (invariantGradient u (X t)) (invariantGradient u (X t)))
    let A:=fun t=>dot (pd 0 X t) (pd 2 X t)
    let D:=fun t=>dot (pd 1 X t) (pd 2 X t)
    adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z ∧
      adaptedLeafGram (f ∘ X) G A D (fun s=>s^2) (fun s=>s⁻¹) z := by
  intro G A D
  have two := (smooth.and cols).and law
  have facts (t) (col : pd 0 X t=m (X t) ∧ pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t)))
      (unit : dot (m (X t)) (m (X t))=1) (perp : dot (m (X t)) (invariantGradient u (X t))=0) :
      dot (pd 0 X t) (pd 0 X t)=1 ∧ dot (pd 0 X t) (pd 1 X t)=0 ∧ dot (pd 1 X t) (pd 1 X t)=G t^2 := by
    obtain ⟨mw,_,ww,_⟩:=director_frame_metric unit perp
    rw [col.1,col.2]
    exact ⟨unit,mw,ww.trans (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).symm⟩
  constructor
  · filter_upwards [two] with t ⟨⟨_,label,c⟩,h⟩
    obtain ⟨p,q,r⟩:=facts t c h.1 h.2.1
    exact ⟨p,q,by simpa using r,by rw [one_mul]; rfl,by rw [one_mul]; rfl⟩
  filter_upwards [two] with t ⟨⟨⟨sx,sf⟩,label,c⟩,h⟩
  obtain ⟨p,q,r⟩:=facts t c h.1 h.2.1
  have k (i j : Fin 3) : metricEntry (f ∘ X) i j t= (t 2)⁻¹*dot (pd i X t) (pd j X t)+
      ((t 2)^2-(t 2)⁻¹)*dot (pd 0 X t) (pd i X t)*dot (pd 0 X t) (pd j X t) := by
    have eq (i : Fin 3) : pd i (f ∘ X) t=fderiv ℝ f (X t) (pd i X t) := by
      unfold pd;rw [fderiv_comp t sf sx,ContinuousLinearMap.comp_apply]
    change dot (pd i (f ∘ X) t) (pd j (f ∘ X) t)=_
    rw [eq,eq,h.2.2,label,←c.1]
  simp only [k,p,q,r,A,D,mul_one,mul_zero,add_zero,zero_add]; constructor <;> try ring
  refine ⟨?_,?_,?_,?_⟩ <;> ring
end
end Ericksen.Variable
