import Ericksen.PhysicalSphereBochner

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff
private theorem diff_div {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (ng : g x≠0) : DifferentiableAt ℝ (fun z=>f z/g z) x := by simpa [div_eq_mul_inv] using df.mul (dg.inv ng)
attribute [local fun_prop] diff_div

/-- Cramer's two slope profiles as functions of both real coordinates,
with the two pressure constants held fixed. -/
def pressureProfile (L K S U : ℝ) (i : Fin 2) (z : ℝ × ℝ) :=
  rankSlopes L K z.1 z.2 (S-6*z.1) (U-6/z.1) i

/-- Both rational slope profiles are differentiable at every regular value. -/
theorem pressure_profiles_regular (L K S U : ℝ) {u s : ℝ} (good : (u,s)∈regularRankValues L K) (i : Fin 2) :
    DifferentiableAt ℝ (pressureProfile L K S U i) (u,s) := by
  obtain ⟨nu,ps,nm,nd⟩:=good
  have ns:=ps.ne'
  have two (j : Fin 2) : j=0 ∨ j=1:=by fin_cases j <;> decide
  have hD : DifferentiableAt ℝ (fun z : ℝ × ℝ=>transverseShape L K z.1 z.2) (u,s) := by unfold transverseShape;fun_prop (disch:=assumption)
  have hA : DifferentiableAt ℝ (fun z : ℝ × ℝ=>longitudinalShape L K z.1 z.2) (u,s) := by unfold longitudinalShape;fun_prop (disch:=first | assumption | positivity)
  have hH : DifferentiableAt ℝ (fun z : ℝ × ℝ=>shearSquare L K z.1 z.2) (u,s) := by unfold shearSquare;fun_prop (disch:=first | assumption | positivity)
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ=>transverseS L K z.1 z.2) (u,s) := by unfold transverseS;fun_prop (disch:=first | assumption | positivity)
  have ha : DifferentiableAt ℝ (fun z : ℝ × ℝ=>longitudinalS L K z.1 z.2) (u,s) := by unfold longitudinalS;fun_prop (disch:=first | assumption | positivity)
  have hs : DifferentiableAt ℝ (fun z : ℝ × ℝ=>shearSquareS L K z.1 z.2) (u,s) := by unfold shearSquareS;fun_prop
  have ud : DifferentiableAt ℝ (fun z : ℝ × ℝ=>transverseU L z.1 z.2) (u,s) := by unfold transverseU;fun_prop (disch:=first | assumption | positivity)
  have ua : DifferentiableAt ℝ (fun z : ℝ × ℝ=>longitudinalU L z.1 z.2) (u,s) := by unfold longitudinalU;fun_prop (disch:=first | assumption | positivity)
  have us : DifferentiableAt ℝ (fun z : ℝ × ℝ=>shearSquareU L K z.1 z.2) (u,s) := by unfold shearSquareU;fun_prop (disch:=first | assumption | positivity)
  have mat (i j : Fin 2) : DifferentiableAt ℝ (fun z : ℝ × ℝ=>rankMatrix L K z.1 z.2 i j) (u,s) := by
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;> simp only [rankMatrix,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    all_goals fun_prop (disch:=first | assumption | exact mul_ne_zero (by norm_num) nm | exact mul_ne_zero (by norm_num) nu | positivity)
  have dt : DifferentiableAt ℝ (fun z : ℝ × ℝ=>(rankMatrix L K z.1 z.2).det) (u,s) := by simp only [det_fin_two];fun_prop
  have rhs (j : Fin 2) : DifferentiableAt ℝ (fun z : ℝ × ℝ=>rankRhs L K z.1 z.2 (S-6*z.1) (U-6/z.1) j) (u,s) := by
    rcases two j with rfl|rfl <;> simp only [rankRhs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    all_goals fun_prop (disch:=first | assumption | exact mul_ne_zero (by norm_num) nm | exact mul_ne_zero (by norm_num) nu | positivity)
  change DifferentiableAt ℝ (fun z : ℝ × ℝ=>rankSlopes L K z.1 z.2 (S-6*z.1) (U-6/z.1) i) (u,s)
  rcases two i with rfl|rfl <;> simp only [pressureProfile,rankSlopes,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  all_goals fun_prop (disch:=assumption)

/-- The Cartesian directional derivative of a two-variable profile is the
sum of its two ordinary partial derivatives times the material coordinate rates. -/
theorem sphere_profile_chain (X : V → V) (h : ℝ × ℝ → ℝ) {u s : V → ℝ} {x : V}
    (du : DifferentiableAt ℝ u x) (ds : DifferentiableAt ℝ s x) (dh : DifferentiableAt ℝ h (u x,s x)) :
    along X (fun z=>h (u z,s z)) x =
    deriv (fun c=>h (c,s x)) (u x)*along X u x + deriv (fun c=>h (u x,c)) (s x)*along X s x := by
  let D:=fderiv ℝ h (u x,s x)
  have xu : HasDerivAt (fun c : ℝ=>(c,s x)) (1,0) (u x):=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have xs : HasDerivAt (fun c : ℝ=>(u x,c)) (0,1) (s x):=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have e:=dh.hasFDerivAt.comp x (du.hasFDerivAt.prodMk ds.hasFDerivAt)
  have eu:=dh.hasFDerivAt.comp_hasDerivAt (u x) xu
  have es:=dh.hasFDerivAt.comp_hasDerivAt (s x) xs
  change HasDerivAt (fun c=>h (c,s x)) (D (1,0)) _ at eu
  change HasDerivAt (fun c=>h (u x,c)) (D (0,1)) _ at es
  rw [eu.deriv,es.deriv]
  change fderiv ℝ (h ∘ fun z=>(u z,s z)) x (X x)=_
  rw [e.fderiv]
  change D (along X u x,along X s x)=_
  have split : (along X u x,along X s x)=along X u x • ((1,0):ℝ × ℝ)+along X s x • (0,1):=by ext <;> simp
  rw [split,map_add,map_smul,map_smul];simp [mul_comm]

/-- Chain rule for the reconstructed squared shear in arbitrary scalar
directions at nonzero u and s. -/
theorem shear_square_curve {u s : ℝ → ℝ} {a b : ℝ} (L K : ℝ) (du : HasDerivAt u a 0) (ds : HasDerivAt s b 0)
    (nu : u 0≠0) (ns : s 0≠0) :
    HasDerivAt (fun t=>shearSquare L K (u t) (s t))
      (shearSquareU L K (u 0) (s 0)*a+shearSquareS L K (u 0) (s 0)*b) 0 := by
  obtain ⟨d,A⟩:=diagonal_shape_chain L K du ds nu ns
  have h:=(A.mul d).sub ((hasDerivAt_const (0:ℝ) (1:ℝ)).div (du.pow 3) (pow_ne_zero 3 nu))
  convert h using 1
  unfold shearSquareU shearSquareS;field_simp [nu];ring

end
end Ericksen.Plane.Dilation
