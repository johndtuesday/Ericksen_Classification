import Ericksen.SingularRulerMetrics

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Matrix Compatibility CylinderModes

/-- Orthogonality of the normalized spatial and material rulers follows from
the two conserved Cartesian matrices. The unnormalized spatial Gram is diag(d). -/
theorem canonical_ruler_orthogonal (d : V) (pos : ∀ i,0<d i) (X : RulerData)
    (hs : rulerCometric d X.2.1=(1:Mat)) (hm : rulerCometric (fun _=>1) X.2.2.1=(1:Mat)) :
    let U:=stateAxes d X
    let A : Mat:=X.2.2.1
    U.transpose*U=1 ∧ A*A.transpose=1 ∧ gram X.2.1 d := by
  intro U A
  have pu (i):=Real.sqrt_pos.mpr (pos i)
  have sqr (i):=Real.sq_sqrt (pos i).le
  have hu : U*U.transpose=1:=by
    ext a b
    rw [←hs]
    simp only [mul_apply,transpose_apply,rulerCometric]
    apply Finset.sum_congr rfl;intro k _
    change (X.2.1 k a/Real.sqrt (d k))*(X.2.1 k b/Real.sqrt (d k))=_
    rw [div_mul_div_comm,←pow_two,Real.sq_sqrt (pos k).le]
  have hm' : A.transpose*A=1:=by
    ext a b;rw [←hm];simp only [rulerCometric,div_one,mul_apply,transpose_apply,A]
  have ut:=mul_eq_one_comm.mp hu
  refine ⟨ut,mul_eq_one_comm.mp hm',?_⟩
  intro i j
  have h:=congrArg (fun M : Mat=>M i j) ut
  have scalar (i a) : X.2.1 i a=Real.sqrt (d i)*U a i:=by dsimp [U,stateAxes];field_simp [(pu i).ne']
  calc
    _=(Real.sqrt (d i)*Real.sqrt (d j))*(U.transpose*U) i j:=by
      rw [mul_apply,Finset.mul_sum];apply Finset.sum_congr rfl;intro a _
      change X.2.1 i a*X.2.1 j a=_
      rw [scalar i a,scalar j a];simp only [transpose_apply];ring
    _=_:=by rw [ut,one_apply];by_cases e : i=j <;> simp [e,←pow_two,sqr]

/-- Exact factorization of the reconstructed inverse Cartesian gradient between
the two ordered rulers, with positive square-root stretch factors. -/
theorem inverseMatrix_factorization (d : V) (pos : ∀ i,0<d i) (X : RulerData) :
    inverseMatrix d X=Matrix.transpose X.2.2.1*(diagonal fun i=>(Real.sqrt (d i))⁻¹)*(stateAxes d X).transpose := by
  ext a b
  change inverseProjection (cartesianDifferential d X (basisVector b)) a=_
  rw [cartesianDifferential_basis]
  conv_rhs => rw [Matrix.mul_apply];simp only [Matrix.mul_diagonal]
  simp only [cartesianRate,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_apply,mul_diagonal,transpose_apply]
  apply Finset.sum_congr rfl;intro k _
  change (X.2.1 k b/d k)*X.2.2.1 k a=(X.2.2.1 k a*(Real.sqrt (d k))⁻¹)*(X.2.1 k b/Real.sqrt (d k))
  field_simp [(pos k).ne',(Real.sqrt_pos.mpr (pos k)).ne']
  nlinarith only [Real.sq_sqrt (pos k).le,show X.2.1 k b*X.2.2.1 k a*(Real.sqrt (d k))^2=X.2.1 k b*X.2.2.1 k a*d k by rw [Real.sq_sqrt (pos k).le]]

/-- Positive orientation of the two orthogonal rulers and product-one spectrum
give exact unit Jacobian and the measured simple strain, with its supplied axes. -/
theorem canonical_ruler_strain (d : V) (pos : ∀ i,0<d i) (sp : Spectrum d) (prod : (∏ i,d i)=1) (X : RulerData)
    (hs : rulerCometric d X.2.1=(1:Mat)) (hm : rulerCometric (fun _=>1) X.2.2.1=(1:Mat))
    (du : 0<(stateAxes d X).det) (da : 0<Matrix.det X.2.2.1) : rotationRulerConstraints d X := by
  let U:=stateAxes d X
  let A : Mat:=X.2.2.1
  let t:=fun i=>Real.sqrt (d i)
  let D:=diagonal t
  let B:=diagonal (fun i=>(t i)⁻¹)
  obtain ⟨hu,ha,gr⟩:=canonical_ruler_orthogonal d pos X hs hm
  have pu (i) : 0<t i:=Real.sqrt_pos.mpr (pos i)
  have det1 {N : Mat} (h : N*N.transpose=1) (p : 0<N.det) : N.det=1:=by
    have e:=congrArg det h;rw [det_mul,det_transpose,det_one] at e;nlinarith
  have ud : U.det=1:=det1 (mul_eq_one_comm.mp hu) du
  have ad : A.det=1:=det1 ha da
  have tp : ∏ i,t i=1:=by
    have z : (∏ i,t i)^2=1:=by rw [←Finset.prod_pow];simpa only [t,Real.sq_sqrt (pos _).le] using prod
    nlinarith [Finset.prod_pos (s:=Finset.univ) (fun i _=>pu i)]
  have db : D*B=1:=by rw [diagonal_mul_diagonal];ext i j;by_cases e : i=j <;> simp [diagonal_apply,one_apply,e,(pu _).ne']
  have dd : D*D=diagonal d:=by rw [diagonal_mul_diagonal];apply congrArg diagonal;funext i;exact (pow_two (t i)).symm.trans (Real.sq_sqrt (pos i).le)
  have fac : inverseMatrix d X=A.transpose*B*U.transpose:=inverseMatrix_factorization d pos X
  have vol : (inverseMatrix d X).det=1:=by rw [fac,det_mul,det_mul,det_transpose,det_transpose,ud,ad,det_diagonal,Finset.prod_inv_distrib,tp];simp
  have fwd : U*D*A=(inverseMatrix d X).adjugate:=by
    apply forward_eq_adjugate _ vol
    rw [fac];calc
      _=U*D*(A*A.transpose)*B*U.transpose:=by simp only [Matrix.mul_assoc]
      _=1:=by rw [ha,mul_one,Matrix.mul_assoc U D B,db,mul_one,mul_eq_one_comm.mp hu]
  have strain : Frame.stateStrain d X=BlockStress.conjugate U (diagonal d):=by
    change (inverseMatrix d X).adjugate * (inverseMatrix d X).adjugate.transpose=_
    rw [←fwd,transpose_mul,transpose_mul]
    have DT : D.transpose=D:=diagonal_transpose _
    rw [DT]
    calc
      _=U*D*(A*A.transpose)*D*U.transpose:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [ha,mul_one,Matrix.mul_assoc U D D,dd];rfl
  exact ⟨vol,ud,hu,strain,gr,algebraic_selected_jets d sp X.1⟩

end
end Ericksen.Plane.Dilation
