import Ericksen.TiltPhysical

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

def axialFormField (θ τ : V → ℝ) (x : V) := axial x+τ x • normal θ x

def materialMetric (s : Profiles) (θ τ : V → ℝ) (x : V) : Mat :=
  horizontalMetric θ (s.A ∘ τ) (s.M ∘ τ) (s.D ∘ τ) x+
    s.k • tensor (axialFormField θ τ) (axialFormField θ τ) x

def Profiles.verticalMinor (s : Profiles) (z : ℝ) := (s.A z+s.k*z^2)*s.D z-s.M z^2

theorem material_columns (s : Profiles) (θ τ : V → ℝ) (x : V) :
    let C := materialMetric s θ τ x; let z := τ x
    C.mulVec (axial x)=s.k • axialFormField θ τ x ∧
    C.adjugate.mulVec (axial x)=
      -((s.k*z*s.D z) • normal θ x+(-s.k*z*s.M z) • tangent θ x)+s.verticalMinor z • axial x := by
  let R : Mat := fun i j => axes θ j x i
  have unit : R.transpose*R=1 := by
    ext i j; change (∑ a, axes θ i x a*axes θ j x a)=_
    rw [axes_orthonormal θ x i j]; rfl
  have mat : materialMetric s θ τ x=BlockStress.conjugate R (pullbackProfile s (τ x)) := by
    ext i j
    simp [materialMetric,BlockStress.conjugate,pullbackProfile,R,Matrix.mul_apply,Fin.sum_univ_three,
      horizontalMetric,tensor,axes,axialFormField,Pi.add_apply,Pi.smul_apply]; ring
  have col (p : Mat) : p.mulVec (axial x)=fun i => p i 2 := by
    funext i; simp [axial,basisVector,mulVec,dotProduct]
  have zcol : R.transpose.mulVec (axial x)=axial x := by
    rw [col]; funext i; fin_cases i <;> rfl
  dsimp only
  rw [mat,BlockStress.adjugate_conj _ _ unit]
  simp only [BlockStress.conjugate,← mulVec_mulVec,zcol]
  constructor <;> rw [col] <;> funext i <;>
    simp [R,axes,pullbackProfile,adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three,axialFormField,
      Profiles.verticalMinor,Pi.add_apply,Pi.smul_apply] <;> ring

theorem material_ruler (s : Profiles) (θ τ : V → ℝ) (x v w : V) :
    dot ((materialMetric s θ τ x).mulVec v) w=profileRuler θ τ (pullbackProfile s) x v w := by
  simp [materialMetric,horizontalMetric,tensor,axialFormField,profileRuler,pullbackProfile,axes,
    dot,mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply]; ring

/-- In the material normal form the fixed trace pair and determinant determine
the three planar metric profiles up to the sign of the mixed entry. -/
theorem reconstruct_entries {A M D k z L B : ℝ} (hk : k≠0) (hz : z≠0)
    (vol : (borderedMetric (A+k*z^2) M D (k*z) k).det=1)
    (trace : tr (borderedMetric (A+k*z^2) M D (k*z) k)=L)
    (adj : tr (borderedMetric (A+k*z^2) M D (k*z) k).adjugate=B) :
    let E := L-k; let C := B-k⁻¹-k*E
    D=k+C/(k*z^2) ∧ A=E-k*z^2-D ∧ M^2=A*D-k⁻¹ := by
  obtain ⟨h1,h2,h3⟩ := bordered_invariants (A+k*z^2) M D (k*z) k
  rw [h1] at trace; rw [h2] at adj; rw [h3] at vol
  have det : A*D-M^2=1/k := by apply (eq_div_iff hk).2; linear_combination vol
  dsimp only
  refine ⟨?_,by linarith,by rw [one_div] at det; linarith⟩
  rw [eq_comm,← eq_sub_iff_add_eq',eq_comm]
  apply (eq_div_iff (mul_ne_zero hk (pow_ne_zero _ hz))).2
  rw [one_div] at det
  linear_combination adj - k*trace - det

private theorem vdiv_add {X Y : V → V} {x : V} (dx : DifferentiableAt ℝ X x) (dy : DifferentiableAt ℝ Y x) :
    vectorDiv (fun z => X z+Y z) x=vectorDiv X x+vectorDiv Y x := by
  unfold vectorDiv; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  exact DFunLike.congr_fun (fderiv_add (differentiableAt_pi.mp dx i) (differentiableAt_pi.mp dy i)) _

private theorem vdiv_eq {X Y : V → V} {x : V} (eq : X =ᶠ[𝓝 x] Y) : vectorDiv X x=vectorDiv Y x := by
  apply Finset.sum_congr rfl; intro i _
  have h : (fun z => X z i) =ᶠ[𝓝 x] fun z => Y z i := eq.mono fun _ h => congrFun h i
  exact DFunLike.congr_fun h.fderiv_eq _

/-- Reduction of both physical column balances to the two Cartesian quotient divergences. -/
theorem quotient_longitudinal (s : Profiles) (θ τ : V → ℝ) {C : V → Mat} {x : V}
    (metric : C =ᶠ[𝓝 x] materialMetric s θ τ) (hk : s.k≠0) (hθ : DifferentiableAt ℝ θ x)
    (ht : DifferentiableAt ℝ τ x) (reg : s.Regular (τ x)) (ax : along axial τ x=0)
    (P Q : ℝ) (col : vectorDiv (fun y => (C y).mulVec (axial y)) x=s.k*P)
    (inv : vectorDiv (fun y => (C y).adjugate.mulVec (axial y)) x= -Q) :
    vectorDiv (fun y => τ y • normal θ y) x=P ∧
    vectorDiv (fun y => (s.k*τ y*s.D (τ y)) • normal θ y+(-s.k*τ y*s.M (τ y)) • tangent θ y) x=Q := by
  let X := fun y => τ y • normal θ y
  let Y := fun y => (s.k*τ y*s.D (τ y)) • normal θ y+(-s.k*τ y*s.M (τ y)) • tangent θ y
  have az : DifferentiableAt ℝ axial x := differentiableAt_const _
  have da : vectorDiv axial x=0 := by simp [vectorDiv,partialD,axial]
  obtain ⟨n,t⟩ := angle_frame_diff θ hθ
  have dA := reg.A.differentiableAt (by norm_num); have dM := reg.M.differentiableAt (by norm_num); have dD := reg.D.differentiableAt (by norm_num)
  have vm : DifferentiableAt ℝ s.verticalMinor (τ x) := (((dA.add ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).mul dD).sub (dM.pow 2))
  have dX : DifferentiableAt ℝ X x := ht.smul n
  have dY : DifferentiableAt ℝ Y x := ((((differentiableAt_const _).mul ht).mul (dD.comp x ht)).smul n).add
    ((((differentiableAt_const _).mul ht).mul (dM.comp x ht)).smul t)
  have f := metric.mono fun y h => (congrArg (fun A : Mat => A.mulVec (axial y)) h).trans (material_columns s θ τ y).1
  have g := metric.mono fun y h => (congrArg (fun A : Mat => A.adjugate.mulVec (axial y)) h).trans (material_columns s θ τ y).2
  change (fun y => (C y).mulVec (axial y)) =ᶠ[𝓝 x] fun y => s.k • (axial y+X y) at f
  change (fun y => (C y).adjugate.mulVec (axial y)) =ᶠ[𝓝 x] fun y => -Y y+(s.verticalMinor ∘ τ) y • axial y at g
  rw [vdiv_eq f,vdiv_smul (differentiableAt_const _) (az.add dX),vdiv_add az dX,da] at col
  simp [along] at col
  rw [vdiv_eq g,vdiv_add dY.neg ((vm.comp x ht).smul az),vdiv_smul (vm.comp x ht) az,da,along_profile _ ht vm.hasDerivAt,ax] at inv
  have neg : vectorDiv (fun y => -Y y) x= -vectorDiv Y x := by simp [vectorDiv,partialD,fderiv_neg,Finset.sum_neg_distrib]
  rw [neg] at inv
  exact ⟨col.resolve_right hk,by change vectorDiv Y x=Q; linarith⟩

end
end Ericksen.Tilt
