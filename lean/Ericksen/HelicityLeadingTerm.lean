import Ericksen.ConvergentRadialNormalSeries

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Asymptotics CylinderModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Select the least nonzero diagonal Taylor term of the specified analytic
scalar germ. Both the scalar remainder and its first derivative have uniform
order. The chosen degree is positive and its diagonal is nonzero. -/
theorem helicity_first_term {H : E → ℝ} (ana : AnalyticAt ℝ H 0) (zero : H 0=0)
    (active : ¬ (∀ᶠ z in 𝓝 0,H z=0)) :
    ∃ (n : ℕ) (P : E [×(n+1)]→L[ℝ] ℝ),
      (∃ v,homogeneousValue P v≠0) ∧
      jetOrder (fun z=>H z-homogeneousValue P z) (n+2) ∧
      jetOrder (fun z=>fderiv ℝ H z-fderiv ℝ (homogeneousValue P) z) (n+1) ∧
      jetOrder H (n+1) ∧ jetOrder (fderiv ℝ H) n := by
  classical
  obtain ⟨p,hp⟩:=ana
  have ex : ∃ k : ℕ,∃ v, p k (fun _=>v)≠0 := by
    by_contra! allzero
    apply active
    filter_upwards [hp.eventually_hasSum_sub] with z hz
    simpa only [allzero] using hz.unique (show HasSum (fun j=>p j fun _=>z-0) 0 by simp [allzero,hasSum_zero])
  let m:=Nat.find ex
  have nz : ∃ v, p m (fun _=>v)≠0:=Nat.find_spec ex
  have low : ∀ j<m,∀ v : E,p j (fun _=>v)=0:=by
    intro j less v;by_contra h;exact (Nat.find_min ex less) ⟨v,h⟩
  obtain ⟨n,equal⟩ : ∃ n,m=n+1:=by
    cases eq:m with
    | zero =>
      obtain ⟨v,hv⟩:=nz;rw [eq] at hv
      exact False.elim (hv ((hp.coeff_zero _).trans zero))
    | succ n => exact ⟨n,rfl⟩
  rw [equal] at nz low
  let P:=p (n+1)
  have full : p.partialSum (n+2)=homogeneousValue P:=funext (truncated_diagonal p (n+1) low)
  have trunc : p.partialSum (n+1)=fun _=>0:=by
    funext z;apply Finset.sum_eq_zero;intro j hj;exact low j (Finset.mem_range.mp hj) z
  refine ⟨n,P,nz,?_,?_,?_,?_⟩
  · simpa only [jetOrder,zero_add,full] using hp.isBigO_sub_partialSum_pow (n+2)
  · simpa only [full] using chartTruncate_derivative_order hp (n+1)
  · simpa only [jetOrder,zero_add,trunc,sub_zero] using hp.isBigO_sub_partialSum_pow (n+1)
  · simpa only [trunc,fderiv_const,Pi.zero_apply,sub_zero] using chartTruncate_derivative_order hp n

/-- The velocity error after its linear part is uniformly quadratic at an
analytic zero of the vector field. -/
theorem helicity_velocity_remainder {X : E → E} (ana : AnalyticAt ℝ X 0) (zero : X 0=0) :
    jetOrder (fun z=>X z-fderiv ℝ X 0 z) 2 := by
  obtain ⟨p,hp⟩:=ana
  have one (v : E) : p 1 (fun _=>v)=fderiv ℝ X 0 v:=by rw [hp.hasFDerivAt.fderiv];rfl
  simpa [jetOrder,FormalMultilinearSeries.partialSum,Finset.sum_range_succ,hp.coeff_zero,zero,one]
    using hp.isBigO_sub_partialSum_pow 2

/-- The difference between a linear transport derivative and its prescribed
weight is itself represented by an ordered homogeneous multilinear form. -/
theorem helicity_homogeneous_defect {m : ℕ} (P : E [×m]→L[ℝ] ℝ) (L : E →L[ℝ] E) (μ : ℝ) :
    ∃ Q : E [×m]→L[ℝ] ℝ,∀ z,homogeneousValue Q z=
      fderiv ℝ (homogeneousValue P) z (L z)-μ*homogeneousValue P z := by
  classical
  let S := fun i : Fin m=>P.compContinuousLinearMap (Function.update (fun _=>ContinuousLinearMap.id ℝ E) i L)
  refine ⟨(∑ i,S i)-μ • P,fun z=>?_⟩
  rw [homogeneous_derivative]
  simp only [homogeneousValue,ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  change P (fun j=>(Function.update (fun _ : Fin m=>ContinuousLinearMap.id ℝ E) i L j) z)=_
  apply congrArg P;funext j;by_cases h:j=i
  · subst j;simp
  · rw [Function.update_of_ne h,Function.update_of_ne h];rfl

end
end Ericksen.Plane.Dilation
