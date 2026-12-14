import Ericksen.VolumeJetDifferentiation

namespace Ericksen.Variable
open Ericksen.Compatibility Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Differentiate the Frobenius contraction using the actual Cartesian
partials of both matrix fields. -/
theorem partial_matrix_pair {A H : V→Mat} {x : V} (k : Fin 3)
    (a : ∀ i j,DifferentiableAt ℝ (fun z=>A z i j) x)
    (h : ∀ i j,DifferentiableAt ℝ (fun z=>H z i j) x) :
    partialD k (fun z=>matrixPair (A z) (H z)) x =
      matrixPair (matrixPartial k A x) (H x)+matrixPair (A x) (matrixPartial k H x) := by
  simp [matrixPair,matrixPartial,partialD,fderiv_sum,fderiv_mul,a,h,(a _ _).mul (h _ _),
    DifferentiableAt.sum,ContinuousLinearMap.sum_apply,Finset.sum_add_distrib,mul_comm,add_comm]

/-- Twice differentiating det J = 1 gives the exact inhomogeneous
constraint on the pure second derivative. The source contains first
derivatives of J only. -/
theorem volume_second_constraint {J : V→Mat} {x : V}
    (s : ∀ i j,ContDiffAt ℝ 2 (fun z=>J z i j) x) (vol : ∀ᶠ z in 𝓝 x,(J z).det=1) (k : Fin 3) :
    matrixPair (J x).adjugate.transpose (matrixPartial k (matrixPartial k J) x) =
      -matrixPair (cofactorRate (J x) (matrixPartial k J x)) (matrixPartial k J x) := by
  have near : ∀ᶠ z in 𝓝 x,∀ i j,DifferentiableAt ℝ (fun u=>J u i j) z :=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>((s i j).eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide)
  have tangent : (fun z=>matrixPair (J z).adjugate.transpose (matrixPartial k J z)) =ᶠ[𝓝 x] fun _=>0 :=
    (near.and vol.eventually_nhds).mono fun _ h=>volume_tangent_constraint h.1 h.2 k
  have cof (i j : Fin 3) : DifferentiableAt ℝ (fun z=>(J z).adjugate.transpose i j) x := by
    fin_cases i <;> fin_cases j <;> simp only [transpose_apply,adjugate_fin_three,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
      repeat first | apply DifferentiableAt.add | apply DifferentiableAt.sub | apply DifferentiableAt.neg | apply DifferentiableAt.mul | exact near.self_of_nhds _ _
  have ds (i j : Fin 3) : DifferentiableAt ℝ (fun z=>matrixPartial k J z i j) x :=
    (((s i j).fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector k))).differentiableAt le_rfl
  have diff:=DFunLike.congr_fun (tangent.fderiv_eq (𝕜:=ℝ)) (basisVector k)
  change partialD k (fun z=>matrixPair (J z).adjugate.transpose (matrixPartial k J z)) x=_ at diff
  rw [partial_matrix_pair k cof ds,partial_cofactor_rate near.self_of_nhds] at diff
  simpa [eq_neg_iff_add_eq_zero,add_comm] using diff

/-- Two coordinate partials commute for a C² scalar. -/
theorem spatial_partials_commute {f : V→ℝ} {x : V} (h : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialD i (partialD j f) x=partialD j (partialD i f) x := by
  have d:=commutes_on_scalar (fun _=>basisVector i) (fun _=>basisVector j) f x h (differentiableAt_const _) (differentiableAt_const _)
  simpa [partialD,along,bracket,sub_eq_zero] using d

/-- The Laplacian of the Jacobian equals the Jacobian of the Laplacian
componentwise at C³. This commutation accounts for all third derivatives. -/
theorem laplacian_jacobian_commutes {F : V→V} {x : V} (s : ContDiffAt ℝ 3 F x) (i j : Fin 3) :
    partialD j (fun z=>placementLaplacian F z i) x =
      ∑ k : Fin 3, matrixPartial k (matrixPartial k (chartJac F)) x i j := by
  let f:=fun y=>F y i
  have sf : ContDiffAt ℝ 3 f x:=contDiffAt_pi.mp s i
  have one (k : Fin 3) : ContDiffAt ℝ 2 (partialD k f) x :=
    (sf.fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  have two (k : Fin 3) : DifferentiableAt ℝ (partialD k (partialD k f)) x :=
    (((one k).fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector k))).differentiableAt le_rfl
  change fderiv ℝ (fun z=>∑ k : Fin 3,partialD k (partialD k f) z) x (basisVector j)=_
  rw [fderiv_sum (fun k _=>two k),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl;intro k _
  change partialD j (partialD k (partialD k f)) x=partialD k (partialD k (partialD j f)) x
  rw [spatial_partials_commute (one k) j k]
  have g : partialD j (partialD k f) =ᶠ[𝓝 x] partialD k (partialD j f) :=
    (sf.eventually (by decide)).mono fun _ q=>spatial_partials_commute (q.of_le (by decide)) _ _
  exact DFunLike.congr_fun (g.fderiv_eq (𝕜:=ℝ)) _

/-- The contraction of the derivative of the material Laplacian with the
cofactor is an explicit quadratic expression in the Hessian. -/
theorem laplacian_volume_source {F : V→V} {x : V} (s : ContDiffAt ℝ 3 F x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1) :
    matrixPair (chartJac F x).adjugate.transpose (chartJac (placementLaplacian F) x)=
      -∑ k : Fin 3,matrixPair (cofactorRate (chartJac F x) (matrixPartial k (chartJac F) x))
        (matrixPartial k (chartJac F) x) := by
  have entry (i j : Fin 3) : ContDiffAt ℝ 2 (fun z=>chartJac F z i j) x :=
    ((contDiffAt_pi.mp s i).fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  rw [←Finset.sum_neg_distrib]; simp_rw [← volume_second_constraint entry vol]
  simp only [matrixPair,chartJac,laplacian_jacobian_commutes s,Finset.mul_sum,Fin.sum_univ_three]
  ring

end
end Ericksen.Variable
