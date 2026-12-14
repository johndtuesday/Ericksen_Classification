import Ericksen.DirectorProjectorForce
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
noncomputable section

/-- The three spectral moment rows in B.2 separate every vector projector
force on a simple positive spectrum. Each force is a scalar multiple of the
same measured normal, including when one or more right-hand sides vanish. -/
theorem simple_projector_forces (d a : V) (F : Fin 3 → V) (n : V)
    (pos : ∀ i,0<d i) (distinct : Function.Injective d)
    (rows : (∑ i,F i)=a 0 • n ∧ (∑ i,d i • F i)=a 1 • n ∧ (∑ i,(d i)⁻¹ • F i)=a 2 • n) :
    ∃ h : V,∀ i,F i=h i • n := by
  let J : Mat:=![fun _=>1,d,fun i=>(d i)⁻¹]
  have det : J.det*((d 0)*(d 1)*(d 2))=(d 1-d 0)*(d 2-d 0)*(d 2-d 1) := by
    have eq : J*diagonal d=(![d,fun i=>d i^2,fun _=>1] : Mat) := by
      ext i j; rw [Matrix.mul_diagonal];fin_cases i <;> simp [J,pow_two,(pos j).ne']
    have v := congrArg Matrix.det eq
    rw [det_mul,det_diagonal,Fin.prod_univ_three] at v
    rw [v,Matrix.det_fin_three];simp;ring
  have gap {i j : Fin 3} (h : i≠j) : d i-d j≠0 := sub_ne_zero.mpr fun eq=>h (distinct eq)
  have nz : J.det≠0 := by
    intro e;rw [e,zero_mul] at det
    exact (mul_ne_zero (mul_ne_zero (gap (by decide : (1:Fin 3)≠0)) (gap (by decide : (2:Fin 3)≠0))) (gap (by decide : (2:Fin 3)≠1))) det.symm
  let E : Mat:=fun i j=>F i j
  let K : Mat:=fun i j=>a i*n j
  have eq : J*E=K := by
    ext i j; fin_cases i
    · simpa [J,E,K,Matrix.mul_apply,Finset.sum_apply] using congrFun rows.1 j
    · simpa [J,E,K,Matrix.mul_apply,Finset.sum_apply] using congrFun rows.2.1 j
    · simpa [J,E,K,Matrix.mul_apply,Finset.sum_apply] using congrFun rows.2.2 j
  have back := congrArg (fun H=>J⁻¹*H) eq
  change J⁻¹*(J*E)=J⁻¹*K at back
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz),one_mul] at back
  refine ⟨J⁻¹.mulVec a,fun i=>?_⟩
  ext j;have h:=congrFun (congrFun back i) j
  simpa [E,K,Matrix.mul_apply,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc] using h

/-- A normal projector whose row divergence is parallel to its own unit
director has straight normal lines; the parallel coefficient is exactly
the divergence of that director. -/
theorem normal_projector_straight {n : V → V} {x : V} {p : ℝ}
    (dn : DifferentiableAt ℝ n x) (unit : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1)
    (force : divergence (fun y=>axialTensor 0 1 (n y)) x=p • n x) :
    fderiv ℝ n x (n x)=0 ∧ (jac n x).trace=p := by
  have div:=axial_tensor_divergence (a:=fun _=>0) (b:=fun _=>1) (differentiableAt_const 0) (differentiableAt_const 1) dn
  have gz : invariantGradient (fun _=>(0:ℝ)) x=0 := by ext i;simp [invariantGradient,pd]
  rw [div,gz,fderiv_const] at force
  simp only [ContinuousLinearMap.zero_apply,one_mul,zero_add,one_smul] at force
  have e:=congrArg (dotProduct (n x)) force
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show dotProduct (n x) (n x)=1 from unit.self_of_nhds,mul_one,
    show dotProduct (n x) (fderiv ℝ n x (n x))=0 from director_acceleration_perp dn unit,add_zero] at e
  rw [e] at force
  exact ⟨add_eq_left.mp force,by simpa using e⟩

/-- At a simple normal with equal tangent eigenvalues, a normal strain
force again gives straight normals, allowing both scalar eigenvalues to vary. -/
theorem two_eigenvalue_normal_straight {n : V → V} {a b : V → ℝ} {x : V} {p k : ℝ}
    (dn : DifferentiableAt ℝ n x) (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (unit : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1) (gap : b x≠0)
    (label : invariantGradient a x=k • n x)
    (force : divergence (fun y=>axialTensor (a y) (b y) (n y)) x=p • n x) :
    fderiv ℝ n x (n x)=0 := by
  have h:=force;rw [axial_tensor_divergence da db dn,label,←add_smul] at h
  generalize k+((fderiv ℝ b x) (n x)+b x*(jac n x).trace)=v at h
  have e:=congrArg (dotProduct (n x)) h
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show dotProduct (n x) (n x)=1 from unit.self_of_nhds,
    show dotProduct (n x) (fderiv ℝ n x (n x))=0 from director_acceleration_perp dn unit,mul_one,mul_zero,add_zero] at e
  rw [e] at h
  exact (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left gap
end
end Ericksen.Variable
