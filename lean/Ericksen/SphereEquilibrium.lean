import Ericksen.SphereChart

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian BlockStress
namespace F4

def sourceRadius (e C u : ℝ) := root3 (e*((Real.sqrt u)^3-C))
def strainAt (e C u : ℝ) : Block :=
  let R := sourceRadius e C u
  let r := Real.sqrt u
  ⟨(e*R^2/r^2)^2,(r/R)^2,0,(r/R)^2⟩

theorem recover_radius (e C R : ℝ) (unit : e*e=1) (hR : 0<R) (hp : 0<e*R^3+C) :
    sourceRadius e C (radius e C R ^ 2) = R := by
  have hr : 0 < radius e C R := Real.rpow_pos_of_pos hp _
  rw [sourceRadius,Real.sqrt_sq hr.le,show radius e C R ^ 3 = _ from root3_cube hp.le,add_sub_cancel_right,
    ← mul_assoc,unit,one_mul,root3,← Real.rpow_natCast_mul hR.le]
  norm_num

private lemma strain_smooth {e C u : ℝ} (hu : 0<u) (hv : 0<e*((Real.sqrt u)^3-C)) :
    SmoothBlockAt (strainAt e C) u := by
  have r := (Real.hasDerivAt_sqrt hu.ne').differentiableAt
  have R := (Real.hasDerivAt_rpow_const (p := (1/3:ℝ)) (Or.inl hv.ne')).differentiableAt.comp u
    (((r.pow 3).sub_const C).const_mul e)
  have rne := (Real.sqrt_pos.mpr hu).ne'
  have Rne : sourceRadius e C u ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
  have a := (((R.pow 2).const_mul e).div (r.pow 2) (pow_ne_zero 2 rne)).pow 2
  have b := (r.div R Rne).pow 2
  exact ⟨a,b,differentiableAt_const _,b⟩

private lemma orth_mul {Q S : Mat} (hQ : Q.transpose*Q=1) (hS : S.transpose*S=1) :
    (Q*S).transpose*(Q*S)=1 := by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Q.transpose,hQ,one_mul,hS]

private lemma diag_mul (a b c x y z : ℝ) :
    diag3 a b c * diag3 x y z = diag3 (a*x) (b*y) (c*z) := by
  rw [diag3,diag3,diagonal_mul_diagonal]
  funext i
  fin_cases i <;> rfl

private lemma radial_column (Q : Mat) (C : ℝ) (q : V) (i : Fin 3) :
    current Q C q i = radius Q.det C (q 0) * (Q*axes (q 1) (q 2)) i 0 := by
  simp [current,spherical,axes,F3.rotation,mulVec,dotProduct,mul_apply,Fin.sum_univ_three]
  ring

private lemma radius_from_axes {U : Mat} {y : V} {r : ℝ} (orth : U.transpose*U=1)
    (col : ∀ i, y i=r*U i 0) : sphereRadiusSq y=r^2 := by
  have h := congrArg (fun M : Mat => M 0 0) orth
  simp [mul_apply,Fin.sum_univ_three] at h
  simp only [sphereRadiusSq,col]
  linear_combination r^2*h

private lemma tensor_from_axes (U : Mat) (orth : U.transpose*U=1) (r : ℝ) (hr : r ≠ 0)
    (y : V) (col : ∀ i, y i=r*U i 0) (v : ℝ → Block)
    (hz : (v (r^2)).tz=0) (he : (v (r^2)).zz=(v (r^2)).tt) :
    conjugate U (v (sphereRadiusSq y)).mat = sphericalStress
      (fun s => (v s).tt) (fun s => ((v s).rr-(v s).tt)/s) y := by
  have hu := radius_from_axes orth col
  ext i j
  have h := congrArg (fun M : Mat => M i j) (mul_eq_one_comm.mpr orth)
  simp only [mul_apply,Fin.sum_univ_three,transpose_apply,one_apply] at h
  simp [sphericalStress,hu,conjugate,Block.mat,mul_apply,Fin.sum_univ_three,hz,he,col]
  field_simp [hr]
  by_cases hij : i=j <;> simp only [hij,if_true,if_false,mul_one,mul_zero] at h ⊢ <;>
    linear_combination (r^2*(v (r^2)).tt)*h

theorem chart_factors (Q : Mat) (C : ℝ) (orth : Q.transpose*Q=1) (q : V)
    (hR : 0<q 0) (hp : 0<Q.det*(q 0)^3+C) (hs : Real.sin (q 1)≠0) :
    let R := q 0
    let r := radius Q.det C R
    let S := axes (q 1) (q 2)
    let U := Q*S
    let J := U*diag3 (Q.det*R^2/r^2) (r/R) (r/R)*S.transpose
    DifferentiableAt ℝ source q ∧ DifferentiableAt ℝ (current Q C) q ∧ IsUnit (jac source q) ∧
    J*jac source q = jac (current Q C) q ∧ J.det=1 ∧ U.transpose*U=1 ∧
    J*J.transpose=conjugate U (strainAt Q.det C (sphereRadiusSq (current Q C q))).mat := by
  dsimp only
  let r := radius Q.det C (q 0)
  let S := axes (q 1) (q 2)
  let U := Q*S
  let D := diag3 (Q.det*(q 0)^2/r^2) (r/q 0) (r/q 0)
  have hS := axes_orth (q 1) (q 2)
  have hU := orth_mul orth hS
  have detQ := det_square _ orth
  have hr : 0<r := Real.rpow_pos_of_pos hp _
  have ueq := radius_from_axes hU (radial_column Q C q)
  refine ⟨source_diff q,(current_jac Q C q hp).1,source_unit _ hR hs,?_,?_,hU,?_⟩
  · rw [source_jac,(current_jac Q C q hp).2]
    change U * D * S.transpose * (S * _) = Q * (S * _)
    rw [← Matrix.mul_assoc _ S,Matrix.mul_assoc (U*D),hS,mul_one,Matrix.mul_assoc,
      show D = _ from rfl,diag_mul,← Matrix.mul_assoc Q]
    apply congrArg (fun T : Mat => U*T)
    have e : r/q 0*(q 0*Real.sin (q 1))=r*Real.sin (q 1) := by
      field_simp
      ring
    simp only [mul_one,div_mul_cancel₀ _ hR.ne',e]
    rfl
  · have hd : D.det=Q.det := by
      simp [D,diag3,det_diagonal,Fin.prod_univ_three]
      field_simp [hr.ne',hR.ne']
      ring
    change (Q*S*D*S.transpose).det=1
    rw [det_mul,det_mul,det_mul,det_transpose,hd]
    calc
      _ = (Q.det*Q.det)*(S.det*S.det) := by ring
      _ = 1 := by rw [detQ,det_square _ hS,one_mul]
  · change (U*D*S.transpose)*(U*D*S.transpose).transpose=_
    rw [gram_right _ _ hS,gram_left,ueq]
    apply congrArg (conjugate U)
    have hd : D.transpose=D := diagonal_transpose _
    rw [hd,show D = _ from rfl,diag_mul]
    simp only [strainAt,recover_radius _ _ _ detQ hR hp,Real.sqrt_sq (show 0≤radius Q.det C (q 0) from hr.le)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag3,diagonal_apply,Block.mat,r,pow_two]

/-- Regular F4 equilibrium, including a reversing angular isometry with
negative radial derivative. -/
theorem regular_equilibrium (c : Chart) (g h : Motion) (Q : Mat) (C : ℝ) (orth : Q.transpose*Q=1)
    (q : V) (base : c.base.coords=g.act (source q)) (reg : (Family.sphereSphere Q C orth).regular q)
    (agree : (fun t => (c.place ⟨g.act (source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ current Q C) :
    incompressible c := by
  obtain ⟨hR,hp,hs⟩ := reg
  let r := fun t : V => radius Q.det C (t 0)
  let S := fun t : V => axes (t 1) (t 2)
  let U := fun t : V => Q*S t
  let J := fun t : V => U t * diag3 (Q.det*(t 0)^2/(r t)^2) (r t/t 0) (r t/t 0) * (S t).transpose
  let Y := current Q C
  have ueq (t : V) : sphereRadiusSq (Y t)=(r t)^2 :=
    radius_from_axes (orth_mul orth (axes_orth _ _)) (radial_column Q C t)
  have hr : 0<r q := Real.rpow_pos_of_pos hp _
  have eps := det_square _ orth
  have invpos : 0<Q.det*((Real.sqrt (sphereRadiusSq (Y q)))^3-C) := by
    rw [ueq,Real.sqrt_sq hr.le,show (r q)^3 = _ from root3_cube hp.le,add_sub_cancel_right,← mul_assoc,eps,one_mul]
    exact pow_pos hR _
  have cr : Continuous (fun t : V => Q.det*(t 0)^3+C) := (continuous_const.mul ((continuous_apply 0).pow 3)).add continuous_const
  have posNear := cr.continuousAt.eventually (lt_mem_nhds hp)
  have nearR : ∀ᶠ t : V in 𝓝 q, 0<t 0 := (continuous_apply 0).continuousAt (lt_mem_nhds hR)
  have nearS : ∀ᶠ t : V in 𝓝 q, Real.sin (t 1) ≠ 0 :=
    (Real.continuous_sin.comp (continuous_apply (1 : Fin 3))).continuousAt.eventually_ne hs
  apply framed_equilibrium c g h source Y q base agree (source_map_nhds q hR hs) J U sphereRadiusSq
    (strainAt Q.det C) (model := fun v => sphericalStress (fun u => (v u).tt) (fun u => ((v u).rr-(v u).tt)/u))
  · filter_upwards [nearR,posNear,nearS] with t ht hv hsin
    exact chart_factors Q C orth t ht hv hsin
  · unfold sphereRadiusSq
    fun_prop
  · have pos : 0<sphereRadiusSq (Y q) := (ueq q).symm ▸ pow_pos hr 2
    have ci : Continuous (fun u : ℝ => Q.det*((Real.sqrt u)^3-C)) := continuous_const.mul ((Real.continuous_sqrt.pow 3).sub continuous_const)
    filter_upwards [lt_mem_nhds pos,ci.continuousAt.eventually (lt_mem_nhds invpos)] with u hu hv
    exact strain_smooth hu hv
  · intro W
    filter_upwards [posNear] with t ht
    apply tensor_from_axes _ (orth_mul orth (axes_orth _ _)) (r t) (Real.rpow_pos_of_pos ht _).ne' _ (radial_column Q C t)
      (fun u => (strainAt Q.det C u).stress W)
    · exact (stress_spherical _ _ _).1
    · exact (stress_spherical _ _ _).2
  · intro W v hdiff
    apply sphericalStress_pressure
    filter_upwards [hdiff,lt_mem_nhds (show 0<sphereRadiusSq (Y q) from (ueq q).symm ▸ pow_pos hr 2)] with u hd hu
    exact ⟨hd.2.1,(hd.1.sub hd.2.1).div differentiableAt_id hu.ne'⟩

end F4

theorem incompressible_of_listed_F4 (c : Chart) (Q : Mat) (C : ℝ) (orth : Q.transpose*Q=1)
    (w : listedFamily c (.sphereSphere Q C orth)) : incompressible c :=
  incompressible_of_listed_regular (.sphereSphere Q C orth)
    (fun q h => F4.source_map_nhds q h.1 h.2.2)
    (fun c g h q => F4.regular_equilibrium c g h Q C orth q) c w

end
end Ericksen.Local
