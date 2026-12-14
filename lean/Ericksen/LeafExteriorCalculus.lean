import Ericksen.SingleLeafTwistExclusion
import Ericksen.LocalPrimitive
import Ericksen.IsochoricInverseChart

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A Cartesian one-form field on the physical patch. -/
abbrev LeafForm := V → V →L[ℝ] ℝ

/-- Exterior derivative measured on two constant Cartesian directions. -/
def leafExterior (a : LeafForm) (y A B : V) : ℝ :=
  fderiv ℝ a y A B-fderiv ℝ a y B A

/-- Pullback of a measured covector by the actual derivative of a chart. -/
def leafPull (f : V → V) (a : LeafForm) (y : V) : V →L[ℝ] ℝ :=
  (a (f y)).comp (fderiv ℝ f y)

/-- Smoothness of the pulled-back covector. -/
theorem leaf_pull_smooth {f : V → V} {a : LeafForm} {y : V}
    (sf : ContDiffAt ℝ ∞ f y) (sa : ContDiffAt ℝ ∞ a (f y)) :
    ContDiffAt ℝ ∞ (leafPull f a) y :=
  (sa.comp y sf).clm_comp (sf.fderiv_right (by simp))

/-- The Hessian of a coordinate change cancels in the alternating derivative.
This statement uses only C² at the mark and differentiability of the form there. -/
theorem leaf_exterior_pull {f : V → V} {a : LeafForm} {y : V} (sf : ContDiffAt ℝ 2 f y)
    (sa : DifferentiableAt ℝ a (f y)) (A B : V) :
    leafExterior (leafPull f a) y A B=leafExterior a (f y) (fderiv ℝ f y A) (fderiv ℝ f y B) := by
  have df:=(sf.differentiableAt (by decide)).hasFDerivAt
  have ddf:=(sf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have d:=(sa.hasFDerivAt.comp y df).clm_comp ddf.hasFDerivAt
  have rate (S T : V) : fderiv ℝ (leafPull f a) y S T=
      a (f y) (fderiv ℝ (fderiv ℝ f) y S T)+fderiv ℝ a (f y) (fderiv ℝ f y S) (fderiv ℝ f y T) := by
    rw [show fderiv ℝ (leafPull f a) y=_ from d.fderiv];rfl
  simp only [leafExterior,rate,sf.isSymmSndFDerivAt (by norm_num [minSmoothness]) A B];ring

/-- The cyclic exterior equations for the pressure-scaled principal coframe
on a patch with the first normal integrable, in the order (3,1,2). -/
def leafCyclic (a : Fin 3 → LeafForm) (k₁ k₂ : V → ℝ) (y : V) : Prop :=
  ∀ A B,leafExterior (a 0) y A B=0 ∧
    leafExterior (a 1) y A B=k₁ y*(a 2 y A*a 0 y B-a 2 y B*a 0 y A) ∧
    leafExterior (a 2) y A B=k₂ y*(a 0 y A*a 1 y B-a 0 y B*a 1 y A)

/-- The cyclic equations hold in every smooth change of coordinates with
the same scalar coefficients composed with the change. -/
theorem leaf_cyclic_pull {f : V → V} {a : Fin 3 → LeafForm} {k₁ k₂ : V → ℝ} {y : V}
    (sf : ContDiffAt ℝ 2 f y) (sa : ∀ i,DifferentiableAt ℝ (a i) (f y))
    (eq : leafCyclic a k₁ k₂ (f y)) :
    leafCyclic (fun i=>leafPull f (a i)) (k₁ ∘ f) (k₂ ∘ f) y := by
  intro A B
  simpa only [leaf_exterior_pull sf (sa _),leafPull,ContinuousLinearMap.comp_apply,Function.comp_apply] using
    eq (fderiv ℝ f y A) (fderiv ℝ f y B)

end
end Ericksen.OneTwist
