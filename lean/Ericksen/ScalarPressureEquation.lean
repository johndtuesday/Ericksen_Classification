import Ericksen.DifferentiatedVolumeEquation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Positive pressure coefficient obtained by eliminating the derivative
of the volume constraint. It uses the Cartesian cofactor of the placement. -/
def pressurePrincipalMatrix (J : Mat) : Mat := J.adjugate*J.adjugate.transpose

/-- The second-order pressure source. H carries the three derivatives of
the Jacobian, g the material pressure gradient. Every entry is polynomial
in these jet variables. -/
def pressureLowerTerms (J : Mat) (H : Fin 3→Mat) (g : V) : ℝ :=
  let A:=J.adjugate.transpose
  (∑ k,matrixPair (cofactorRate J (H k)) (H k))+
    ∑ i,∑ j,A i j*((cofactorRate J (H j)).mulVec g) i

/-- Differentiate the physical momentum row on a finite-regularity germ.
The Hessian of pressure and the differentiated cofactor appear separately. -/
theorem momentum_partial {F : V→V} {P : V→ℝ} {x : V} (s : ContDiffAt ℝ 3 F x)
    (p : ContDiffAt ℝ 2 P x) (momentum : ∀ᶠ y in 𝓝 x,
      placementLaplacian F y=(chartJac F y).adjugate.transpose.mulVec (fun j=>partialD j P y)) (i j : Fin 3) :
    let J:=chartJac F x; let H:=matrixPartial j (chartJac F) x
    partialD j (fun y=>placementLaplacian F y i) x =
      (cofactorRate J H).mulVec (fun k=>partialD k P x) i +
        ∑ k,J.adjugate.transpose i k*partialD j (partialD k P) x := by
  intro J H
  have d (a b : Fin 3) : DifferentiableAt ℝ (fun z=>chartJac F z a b) x :=
    (((contDiffAt_pi.mp s a).fderiv_right (m:=2) (by decide)).clm_apply
      (contDiffAt_const (c:=basisVector b))).differentiableAt (by decide)
  have cof (k : Fin 3) := cofactor_entry_diff (s.of_le (by decide)) k i
  have dp (k : Fin 3) : DifferentiableAt ℝ (partialD k P) x :=
    ((p.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=basisVector k))).differentiableAt le_rfl
  have germ : (fun z=>placementLaplacian F z i) =ᶠ[𝓝 x]
      fun z=>∑ k,(chartJac F z).adjugate k i*partialD k P z := momentum.mono fun _ h=>congrFun h i
  change fderiv ℝ _ x _=_
  rw [germ.fderiv_eq,fderiv_sum (fun k _=>(cof k).mul (dp k)),ContinuousLinearMap.sum_apply]
  have rate:=partial_cofactor_rate d j
  rw [show cofactorRate J H=matrixPartial j (fun z=>(chartJac F z).adjugate.transpose) x from rate.symm]
  simp only [Matrix.mulVec,dotProduct,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [fderiv_mul (cof k) (dp k)]
  change (chartJac F x).adjugate k i*_+partialD k P x*_=_*partialD k P x+_*_
  let a := (chartJac F x).adjugate k i
  let b := partialD j (partialD k P) x
  let c := partialD k P x
  let e := partialD j (fun z=>(chartJac F z).adjugate k i) x
  change a*b+c*e=e*c+a*b
  ring

/-- Every finite-regularity mixed solution solves a scalar second-order
equation for pressure. All third placement derivatives cancel by the
twice differentiated unit-volume equation. -/
theorem scalar_pressure_equation {F : V→V} {P : V→ℝ} {x : V} (s : ContDiffAt ℝ 3 F x)
    (p : ContDiffAt ℝ 2 P x) (sys : ∀ᶠ y in 𝓝 x,
      mixedResidual (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0)) :
    matrixPair (pressurePrincipalMatrix (chartJac F x))
      (fun i j=>partialD j (partialD i P) x) +
      pressureLowerTerms (chartJac F x) (fun k=>matrixPartial k (chartJac F) x) (fun k=>partialD k P x)=0 := by
  have vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1 := sys.mono fun y h=>sub_eq_zero.mp (congrArg Prod.snd h)
  have mom : ∀ᶠ y in 𝓝 x,placementLaplacian F y=(chartJac F y).adjugate.transpose.mulVec
      (fun j=>partialD j P y) := sys.mono fun y h=>sub_eq_zero.mp (congrArg Prod.fst h)
  have jac := laplacian_volume_source s vol
  let J:=chartJac F x
  let H:=fun k=>matrixPartial k (chartJac F) x
  let g:=fun j=>partialD j P x
  change (∑ i,∑ j,J.adjugate j i*partialD j (fun y=>placementLaplacian F y i) x)=_ at jac
  simp_rw [momentum_partial s p mom] at jac
  change (∑ i,∑ j,J.adjugate j i*((cofactorRate J (H j)).mulVec g i+
    ∑ k,J.adjugate k i*partialD j (partialD k P) x))= -∑ k,matrixPair (cofactorRate J (H k)) (H k) at jac
  change (∑ i,∑ j,(J.adjugate*J.adjugate.transpose) i j*partialD j (partialD i P) x)+
    ((∑ k,matrixPair (cofactorRate J (H k)) (H k))+∑ i,∑ j,J.adjugate j i*(cofactorRate J (H j)).mulVec g i)=0
  simp only [Fin.sum_univ_three,mul_apply,transpose_apply] at jac ⊢
  linear_combination jac

end
end Ericksen.Variable
