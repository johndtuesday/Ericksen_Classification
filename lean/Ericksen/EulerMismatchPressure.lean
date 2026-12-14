import Ericksen.WholeSphereWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- The source Euler field minus the Piola pullback of the target Euler
field. At determinant one the adjugate is the actual inverse derivative. -/
def eulerMismatchField (F : V→V) (q p x : V) := (x-q)-piolaFlux F (fun y=>y-p) x

/-- With determinant one, the physical derivative sends Z to the difference
between the two actual radial velocities. -/
theorem euler_mismatch_push (F : V→V) (q p x : V) (df : DifferentiableAt ℝ F x) (det : (chartJac F x).det=1) :
    fderiv ℝ F x (eulerMismatchField F q p x)=fderiv ℝ F x (x-q)-(F x-p) := by
  rw [eulerMismatchField,map_sub];congr 1
  rw [←mat_action,←chartJac_eq df];change (chartJac F x).mulVec ((chartJac F x).adjugate.mulVec (F x-p))=_
  rw [mulVec_mulVec,mul_adjugate,det,one_smul,one_mulVec]

/-- The centered Euclidean Euler field has Cartesian divergence three. -/
theorem centered_euler_divergence (q x : V) : vectorDiv (fun y=>y-q) x=3 := by
  have h (i : Fin 3) : partialD i (fun y : V=>(y-q) i) x=1:=by
    change fderiv ℝ (fun y : V=>y i-q i) x (basisVector i)=1
    rw [fderiv_sub_const];change fderiv ℝ (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) i) x (basisVector i)=1
    rw [(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) i).fderiv];simp [basisVector]
  simp only [vectorDiv,h,Fin.sum_univ_three];norm_num

/-- The Piola identity proves that Z is divergence-free at each C²
unit-determinant mark, without a pressure or homothety assumption. -/
theorem euler_mismatch_divergence (F : V→V) (q p x : V) (reg : ContDiffAt ℝ 2 F x) (det : (chartJac F x).det=1) :
    vectorDiv (eulerMismatchField F q p) x=0 := by
  let P:=piolaFlux F (fun y=>y-p)
  have dp (i : Fin 3) : DifferentiableAt ℝ (fun y=>P y i) x:=by
    change DifferentiableAt ℝ (fun y=>∑ j,(chartJac F y).adjugate i j*(F y j-p j)) x
    exact DifferentiableAt.sum fun j _=>(cofactor_entry_diff reg i j).mul ((contDiffAt_pi.mp reg j).differentiableAt (by decide) |>.sub_const _)
  have sub : vectorDiv (eulerMismatchField F q p) x=vectorDiv (fun y=>y-q) x-vectorDiv P x:=by
    unfold vectorDiv;rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
    change fderiv ℝ (fun y : V=>(y i-q i)-P y i) x _=_-_
    rw [fderiv_sub ((differentiableAt_apply i x).sub_const _) (dp i)];rfl
  rw [sub,centered_euler_divergence,show vectorDiv P x=_ from piola_divergence reg (differentiableAt_id.sub_const p),
    det,centered_euler_divergence];norm_num

/-- Constant squared stretch trace removes the Gram-energy gradient in
the Cartesian identity div C = (DF)ᵀ ΔF. -/
theorem fixed_gram_laplacian_force (F : V→V) (x : V) {K : ℝ} (reg : ContDiffAt ℝ 2 F x)
    (flat : gramEnergy F =ᶠ[𝓝 x] fun _=>K) :
    divergence (pullMetric F) x=(chartJac F x).transpose.mulVec (placedLaplacian F x) := by
  funext j;rw [gram_divergence reg j]
  have zero : partialD j (gramEnergy F) x=0:=by change fderiv ℝ _ x _=0;rw [flat.fderiv_eq];simp
  rw [zero,zero_add];rfl

/-- The supplied physical pressure evaluated on Z equals the Cartesian
Laplacian work at the mark. Only local Gram constancy and determinant one are used. -/
theorem pressure_on_euler_mismatch (F : V→V) (P : V→ℝ) (q p x : V) {K : ℝ} (reg : ContDiffAt ℝ 2 F x)
    (det : (chartJac F x).det=1) (flat : gramEnergy F =ᶠ[𝓝 x] fun _=>K)
    (balance : pressureBalances (pullMetric F) P x) :
    fderiv ℝ P x (eulerMismatchField F q p x)=dot (placedLaplacian F x) (fderiv ℝ F x (x-q)-(F x-p)) := by
  let Z:=eulerMismatchField F q p x
  have row:=balance.self_of_nhds.2
  have d : fderiv ℝ P x Z=dotProduct (divergence (pullMetric F) x) Z:=by
    rw [differential_basis_sum];simp only [dotProduct,row]
  have df:=reg.differentiableAt (by decide)
  rw [d,fixed_gram_laplacian_force F x reg flat]
  change dotProduct ((chartJac F x).transpose.mulVec (placedLaplacian F x)) Z=_
  rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose]
  change dotProduct ((chartJac F x).mulVec Z) (placedLaplacian F x)=_
  rw [chartJac_eq df,mat_action,euler_mismatch_push F q p x df det];exact dotProduct_comm ..

/-- For an actual based physical frame the prescribed spectrum itself
supplies the locally constant Gram-energy hypothesis. -/
theorem marked_fixed_gram_laplacian {d} (f : BasedFrame d) :
    let F:=placed f.chart;let x:=f.chart.base.coords
    divergence (pullMetric F) x=(chartJac F x).transpose.mulVec (placedLaplacian F x) :=
  fixed_gram_laplacian_force _ _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)) (forward_gram_energy f)

/-- The full physical pressure work on Z equals three times the squared
angular mismatch energy on a regular single-valued unit sphere. -/
theorem regular_sphere_pressure_work (F : V→V) (P : V→ℝ) (Y D : Generator 1) (q p : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (reg : ∀ z,ContDiffAt ℝ 2 F (regularShellMark q U z))
    (law : ∀ z,∀ᶠ y in 𝓝 (regularShellMark q U z),fderiv ℝ F y (Y.field y)=D.field (F y))
    (data : ∀ z∈sphereWorkDomain,let x:=regularShellMark q U z
      (chartJac F x).det=1 ∧ (∃ K,gramEnergy F =ᶠ[𝓝 x] fun _=>K) ∧ pressureBalances (pullMetric F) P x) :
    let X:=regularShellMark q U;let H:=vectorShellProfile F q p U
    (∫ z in sphereWorkDomain,Real.sin z.1*fderiv ℝ P (X z) (eulerMismatchField F q p (X z)))=
      3*∫ z in sphereWorkDomain,let m:=angularMismatch D ω H z.1 z.2;Real.sin z.1*dot m m := by
  intro X H
  apply Eq.trans _ (regular_sphere_vector_energy F Y D q p U ω cy cd ort det spin reg (fun z _=>law z))
  apply setIntegral_congr_fun measurableSet_Icc;intro z hz
  obtain ⟨unit,⟨K,flat⟩,bal⟩:=data z hz
  have a:=pressure_on_euler_mismatch F P q p (X z) (reg z) unit flat bal
  have b:=physical_euler_mismatch F Y D q p U ω z.1 z.2 cy cd ort det spin ((reg z).differentiableAt (by decide)) (law z).self_of_nhds
  change Real.sin z.1*fderiv ℝ P (X z) (eulerMismatchField F q p (X z))=_
  rw [a];exact congrArg (fun v=>Real.sin z.1*dot (placedLaplacian F (X z)) v) b

end
end Ericksen.Plane.Dilation
