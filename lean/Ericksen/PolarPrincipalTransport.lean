import Ericksen.OrbitPlaneTwist
import Ericksen.DevelopedPhaseEnergy

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- Columns of the Cartesian material frame, expressed in the moving
source polar basis at the indicated parameter. -/
def polarMaterialFrame (A : V → Mat) (p : V) : Mat :=
  (F3.rotation (p 1)).transpose*A (F3.source p)

/-- The Cartesian Gram and oriented polar gradient give the same
ordered material principal frame in their respective source bases. -/
theorem material_polar_diagonalization {f : V → V} {A : V → Mat} {d : V} {p : V}
    {R Z ψ : P → ℝ} {κ v : ℝ} (hp : 0<p 0) (df : DifferentiableAt ℝ f (F3.source p))
    (dr : DifferentiableAt ℝ R (radiusHeight p)) (dz : DifferentiableAt ℝ Z (radiusHeight p))
    (dp : DifferentiableAt ℝ ψ (radiusHeight p))
    (agree : f ∘ F3.source =ᶠ[𝓝 p] quotientPlacement R Z ψ κ v)
    (orth : (A (F3.source p)).transpose*A (F3.source p)=1)
    (spec : placementGram f (F3.source p)=BlockStress.conjugate (A (F3.source p)) (diagonal d)) :
    let Q := polarMaterialFrame A p
    let L := unitMeridianGradient R Z ψ κ v (radiusHeight p)
    Q.transpose*Q=1 ∧ L.transpose*L=BlockStress.conjugate Q (diagonal d) := by
  let S := F3.rotation (p 1)
  let T := F3.rotation (κ*p 1+v*ψ (radiusHeight p))
  let L := unitMeridianGradient R Z ψ κ v (radiusHeight p)
  have so : S.transpose*S=1 := F3.rotation_transpose_mul _
  have to' : T.transpose*T=1 := F3.rotation_transpose_mul _
  have grad := unit_gradient_of_placement κ v hp df dr dz dp agree
  change jac f (F3.source p)=T*L*S.transpose at grad
  have J : T.transpose*jac f (F3.source p)*S=L := by
    rw [grad,←Matrix.mul_assoc T.transpose,←Matrix.mul_assoc,to',one_mul,Matrix.mul_assoc,so,mul_one]
  constructor
  · simp only [polarMaterialFrame,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    change _*(S*(S.transpose*_))=_
    rw [←Matrix.mul_assoc S,mul_eq_one_comm.mp so,one_mul,orth]
  · change L.transpose*L=_
    calc
      _=S.transpose*placementGram f (F3.source p)*S := by
        conv_lhs => rw [←J]
        simp only [placementGram,transpose_mul,transpose_transpose,Matrix.mul_assoc,
          ←Matrix.mul_assoc T T.transpose,mul_eq_one_comm.mp to',one_mul]
      _=_ := by rw [spec]; simp only [S,polarMaterialFrame,BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc]

private theorem rotated_vector_deriv (b : V) (t : ℝ) :
    HasDerivAt (fun u => (F3.rotation u).mulVec b)
      ((axisRotation 1).rotation ((F3.rotation t).mulVec b)) t := by
  apply hasDerivAt_pi.mpr
  intro i; fin_cases i
  · convert ((Real.hasDerivAt_cos t).mul_const (b 0)).sub ((Real.hasDerivAt_sin t).mul_const (b 1)) using 1 <;>
      simp [F3.rotation,axisRotation,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]; ring
  · convert ((Real.hasDerivAt_sin t).mul_const (b 0)).add ((Real.hasDerivAt_cos t).mul_const (b 1)) using 1
    all_goals
      simp [F3.rotation,axisRotation,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three]
  · simpa [F3.rotation,axisRotation,Cartesian.linear_apply,mulVec,dotProduct,Fin.sum_univ_three] using
      (hasDerivAt_const t (b 2))

/-- Along each local angular orbit a continuous ordered frame of a
simple strain with angle-independent polar components is transported
by the actual rotation. Only differentiability at the mark is needed
to read the resulting derivative there. -/
theorem polar_principal_transport {A : V → Mat} {d : V} {q : V} (inj : Function.Injective d)
    (sm : ∀ i,DifferentiableAt ℝ (principalColumn A i) (F3.source q))
    (C : P → Mat) (frame : ∀ᶠ p in 𝓝 q, let Q := polarMaterialFrame A p
      Q.transpose*Q=1 ∧ C (radiusHeight p)=BlockStress.conjugate Q (diagonal d)) (i : Fin 3) :
    fderiv ℝ (principalColumn A i) (F3.source q) ((axisRotation 1).field (F3.source q))=
      (axisRotation 1).rotation (principalColumn A i (F3.source q)) := by
  let path := fun t : ℝ => (![q 0,t,q 2] : V)
  have path0 : path (q 1)=q := by ext j; fin_cases j <;> rfl
  have cont : Continuous path := by apply continuous_pi; intro j; fin_cases j <;> first | exact continuous_const | exact continuous_id
  have germ := cont.continuousAt.eventually (path0 ▸ frame)
  let W := polarMaterialFrame A q
  let U := fun t => polarMaterialFrame A (path t)
  have at0 : U (q 1)=W := congrArg (polarMaterialFrame A) path0
  have comp (t : ℝ) : radiusHeight (path t)=radiusHeight q := by ext j; fin_cases j <;> rfl
  have xder : HasDerivAt (fun t => F3.source (path t)) ((axisRotation 1).field (F3.source q)) (q 1) := by
    rw [axis_rotation_field]
    apply hasDerivAt_pi.mpr
    intro j; fin_cases j
    · simpa [F3.source,cyl,path] using (Real.hasDerivAt_cos (q 1)).const_mul (q 0)
    · simpa [F3.source,cyl,path] using (Real.hasDerivAt_sin (q 1)).const_mul (q 0)
    · exact hasDerivAt_const _ _
  have sm0 := sm i
  rw [←path0] at sm0
  have uc (j : Fin 3) : ContinuousAt (fun t => U t j i) (q 1) := by
    have ar (k : Fin 3) : ContinuousAt (fun t => A (F3.source (path t)) k i) (q 1) := by
      simpa only [Function.comp_def,principalColumn_apply] using (continuous_apply k).continuousAt.comp
        (sm0.continuousAt.comp (f:=fun t => F3.source (path t)) xder.continuousAt)
    change ContinuousAt (fun t => ∑ k,F3.rotation t k j*A (F3.source (path t)) k i) (q 1)
    have rc (k : Fin 3) : ContinuousAt (fun t => F3.rotation t k j) (q 1) := by
      fin_cases k <;> fin_cases j <;> simp [F3.rotation] <;> fun_prop
    simp only [Fin.sum_univ_three]
    exact (((rc 0).mul (ar 0)).add ((rc 1).mul (ar 1))).add ((rc 2).mul (ar 2))
  let sign := fun t => (W.transpose*U t) i i
  have sc : ContinuousAt sign (q 1) := by
    change ContinuousAt (fun t => ∑ j,W j i*U t j i) (q 1)
    simp only [Fin.sum_univ_three]
    exact ((continuousAt_const.mul (uc 0)).add (continuousAt_const.mul (uc 1))).add (continuousAt_const.mul (uc 2))
  have base : sign (q 1)=1 := by
    change (W.transpose*U (q 1)) i i=1; rw [at0,frame.self_of_nhds.1]; simp
  have hp : 0<sign (q 1) := base ▸ zero_lt_one
  have same : (fun t => (U t).mulVec (basisVector i)) =ᶠ[𝓝 (q 1)] fun _ => W.mulVec (basisVector i) := by
    filter_upwards [germ,continuousAt_const.eventually_lt sc hp] with t fr positive
    obtain ⟨sq,col⟩ := spectral_column_signs inj frame.self_of_nhds.1 fr.1
      (frame.self_of_nhds.2.symm.trans ((comp t) ▸ fr.2))
    have ss : sign t=1 := by nlinarith only [show sign t*sign t=1 from sq i,positive]
    ext j
    simpa [mulVec,dotProduct,basisVector,show (W.transpose*U t) i i=1 from ss,U,W] using col j i
  let b := W.mulVec (basisVector i)
  have motion : (fun t => principalColumn A i (F3.source (path t))) =ᶠ[𝓝 (q 1)]
      fun t => (F3.rotation t).mulVec b := by
    filter_upwards [same] with t eq
    rw [show b=(U t).mulVec (basisVector i) from eq.symm,mulVec_mulVec]
    change _=(F3.rotation t*((F3.rotation t).transpose*A (F3.source (path t)))).mulVec _
    rw [←Matrix.mul_assoc,mul_eq_one_comm.mp (F3.rotation_transpose_mul _),one_mul]; rfl
  have left := sm0.hasFDerivAt.comp_hasDerivAt (f:=fun t => F3.source (path t)) (q 1) xder
  have sameDer := left.unique ((rotated_vector_deriv b (q 1)).congr_of_eventuallyEq motion)
  rw [path0] at sameDer
  have val : principalColumn A i (F3.source (path (q 1)))=(F3.rotation (q 1)).mulVec b := motion.self_of_nhds
  rw [path0] at val
  rw [sameDer,←val]

end
end Ericksen.Plane.Meridian
