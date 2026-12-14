import Ericksen.ClosureProjection
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

/-- Coefficient of the projection of the radial field onto the axial field,
using the real coordinate dot product in the normalized ambient space. -/
def axialCoefficient (r z : AugmentedIndex → ℝ) : ℝ := dotProduct r z / dotProduct z z

/-- At a dependent pair with nonzero axial vector the scalar projection
recovers the whole radial vector. -/
theorem axial_coefficient_recovers (r z : AugmentedIndex → ℝ) (nz : z≠0)
    (dep : ¬LinearIndependent ℝ ![z,r]) : r=axialCoefficient r z • z := by
  rw [LinearIndependent.pair_iff' nz] at dep
  push_neg at dep
  obtain ⟨a,rfl⟩:=dep
  have den : dotProduct z z≠0 := fun h=>nz (dotProduct_self_eq_zero.mp h)
  simp [axialCoefficient,smul_dotProduct,den]

/-- The scalar projection is differentiable at each point where the
axial field is nonzero. -/
theorem axial_coefficient_differentiable {R Z : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ}
    {x : AugmentedIndex → ℝ} (hr : DifferentiableAt ℝ R x) (hz : DifferentiableAt ℝ Z x)
    (nz : Z x≠0) : DifferentiableAt ℝ (fun y=>axialCoefficient (R y) (Z y)) x := by
  have comp {F : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ} (h : DifferentiableAt ℝ F x)
      (i : AugmentedIndex) : DifferentiableAt ℝ (fun y=>F y i) x :=
    differentiableAt_pi.mp h i
  have dotDiff {F : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ} (h : DifferentiableAt ℝ F x) :
      DifferentiableAt ℝ (fun y=>dotProduct (F y) (Z y)) x :=
    DifferentiableAt.sum fun i _=>(comp h i).mul (comp hz i)
  simpa only [axialCoefficient,div_eq_mul_inv] using
    (dotDiff hr).mul ((dotDiff hz).inv (fun h=>nz (dotProduct_self_eq_zero.mp h)))

/-- Differentiate the equality of fields along the axial curve only.
The affine bracket forces the scalar derivative to be minus one. -/
theorem axial_coefficient_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R Z : E → E} {γ : ℝ → E} {f : ℝ → ℝ} {t a : ℝ}
    (hr : DifferentiableAt ℝ R (γ t)) (hz : DifferentiableAt ℝ Z (γ t))
    (vel : HasDerivAt γ (Z (γ t)) t) (df : HasDerivAt f a t)
    (line : ∀ᶠ s in 𝓝 t,R (γ s)=f s • Z (γ s))
    (bracket : fderiv ℝ Z (γ t) (R (γ t))-fderiv ℝ R (γ t) (Z (γ t))=Z (γ t))
    (nz : Z (γ t)≠0) : a= -1 := by
  have lhs:=hr.hasFDerivAt.comp_hasDerivAt t vel
  have rhs:=df.smul (hz.hasFDerivAt.comp_hasDerivAt t vel)
  have deriv:=lhs.unique (rhs.congr_of_eventuallyEq line)
  simp only [Function.comp_apply] at deriv
  rw [line.self_of_nhds,map_smul,deriv] at bracket
  have eq : (a+1) • Z (γ t)=0 := by
    rw [add_smul,one_smul]
    have h : -(a • Z (γ t))=Z (γ t) := by simpa [sub_add_eq_sub_sub] using bracket
    calc a • Z (γ t)+Z (γ t)=a • Z (γ t)+ -(a • Z (γ t)) := congrArg _ h.symm
         _=0 := add_neg_cancel _
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp eq).resolve_right nz)

/-- Rank-one compact affine-action branch. Only a local axial curve
in the set through each point is required, and all bracket and rank
assumptions are restricted to that set. -/
theorem compact_rank_one_axial_zero (K : Set (AugmentedIndex → ℝ))
    (R Z : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (nonempty : K.Nonempty)
    (compact : IsCompact K) (hr : Differentiable ℝ R) (hz : Differentiable ℝ Z)
    (dep : ∀ x∈K,¬LinearIndependent ℝ ![Z x,R x])
    (bracket : ∀ x∈K,fderiv ℝ Z x (R x)-fderiv ℝ R x (Z x)=Z x)
    (curve : ∀ x∈K,∃ γ : ℝ → AugmentedIndex → ℝ,γ 0=x ∧
      (∀ᶠ t in 𝓝 0,γ t∈K) ∧ HasDerivAt γ (Z x) 0) : ∃ x∈K,Z x=0 := by
  by_contra! no
  let f:=fun x=>axialCoefficient (R x) (Z x)
  have diff (x) (hx : x∈K) : DifferentiableAt ℝ f x :=
    axial_coefficient_differentiable (hr x) (hz x) (no x hx)
  obtain ⟨x,hx,hmax⟩:=compact.exists_isMaxOn nonempty (fun x hx=>(diff x hx).continuousAt.continuousWithinAt)
  obtain ⟨γ,base,inside,vel⟩:=curve x hx
  have atmax : IsLocalMax (f ∘ γ) 0 := by
    filter_upwards [inside] with t ht
    exact (show f (γ t)≤f x from hmax ht).trans_eq (by simp [base,Function.comp_def])
  have df:=(diff x hx).hasFDerivAt
  rw [←base] at df vel
  have speed:=df.comp_hasDerivAt 0 vel
  have gmem : γ 0∈K := base ▸ hx
  have change:=axial_coefficient_deriv (hr _) (hz _) vel speed
    (inside.mono fun t ht=>axial_coefficient_recovers _ _ (no _ ht) (dep _ ht))
    (bracket _ gmem) (no _ gmem)
  linarith [atmax.hasDerivAt_eq_zero speed]

end
end Ericksen.Plane
