import Ericksen.MeasuredPairedLeafRows
import Ericksen.PairedLeafComparisons
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- All the local metric and regularity inputs on the D.1 shared chart.
The second development has normal weight d₃ and horizontal weights d₁,d₂. -/
def sharedPairMetrics (F J : Chart) (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (y : V) : Prop :=
  ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y ∧
    pd 1 P y=0 ∧ pd 2 Q y=0 ∧ ∀ S T,Tilt.derivativeMetric (placed F) y S T=fullLeafMetric u v P Q (fun _=>1) y S T ∧
    Tilt.derivativeMetric (placed J) y S T=fullLeafMetric u v P Q ![d₃,d₁,d₂] y S T

/-- Paired flat rows with the same four measured jets in the two rulers.
This predicate allows arbitrary shift values at the evaluation mark. -/
def twoRulerLeafRows (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (z : V) : Prop :=
  let φ:=doubleLeafMap z (P z) (Q z)
  let U:=leafJet (u ∘ φ) z
  let V₂:=leafJet (v ∘ φ) z
  let p:=leafJet (fun y=>P (φ y)-P z) z
  let q:=leafJet (fun y=>Q (φ y)-Q z) z
  let N:=Real.exp (2*u z)
  let C:=Real.exp (-(2*u z+2*v z))
  let B:=Real.exp (2*v z)
  PairedFlatRows N C B U V₂ p q ∧ PairedFlatRows (d₃*N) (d₁*C) (d₂*B) U V₂ p q

/-- A pair of genuine developments yields the six rows for both rulers
on a neighborhood. Neither shear must be nonzero. -/
theorem shared_pair_curvature {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) :
    ∀ᶠ y in 𝓝 F.base.coords,twoRulerLeafRows u v P Q d₁ d₂ d₃ y := by
  have near (c : Chart) : ∀ᶠ y in 𝓝 c.base.coords,ContDiffAt ℝ ∞ (placed c) y :=
    (show ∀ᶠ y in 𝓝 c.base.coords,y∈c.source from c.openSource.mem_nhds c.hasBase).mono fun y h=>c.smooth.contDiffAt (c.openSource.mem_nhds h)
  have sj:=near J;rw [base] at sj
  have pos (i : Fin 3) : 0<(![d₃,d₁,d₂] : V) i := by fin_cases i;exact p₃;exact p₁;exact p₂
  filter_upwards [eventually_eventually_nhds.mpr (near F),eventually_eventually_nhds.mpr sj,eventually_eventually_nhds.mpr law] with y sf sj h
  obtain ⟨su,sv,sp,sq,_,_,_⟩:=h.self_of_nhds
  have xp:=h.mono fun z hz=>hz.2.2.2.2.1
  have yq:=h.mono fun z hz=>hz.2.2.2.2.2.1
  constructor
  · have rows:=measured_pair_flat (fun _=>1) (fun _=>zero_lt_one) sf (su.of_le (by decide)) (sv.of_le (by decide))
      (sp.of_le (by decide)) (sq.of_le (by decide)) xp yq (h.mono fun _ hz S T=>(hz.2.2.2.2.2.2 S T).1)
    simpa only [measuredPairRows,one_mul] using rows
  · exact measured_pair_flat _ pos sj (su.of_le (by decide)) (sv.of_le (by decide))
      (sp.of_le (by decide)) (sq.of_le (by decide)) xp yq (h.mono fun _ hz S T=>(hz.2.2.2.2.2.2 S T).2)

/-- Horizontal gradient and pure Hessian readings for a profile with
no subtracted offset. -/
theorem double_leaf_profile {g : V → ℝ} {z : V} (c e : ℝ) (sg : ContDiffAt ℝ 2 g z) :
    let j:=leafJet (g ∘ doubleLeafMap z c e) z
    (∀ i : Fin 3,i≠0 → j.grad i=pd i g z) ∧
    (∀ i m : Fin 3,i≠0 → m≠0 → j.hess i m=pd i (pd m g) z) := by
  simpa only [sub_zero,Function.comp_def] using double_leaf_horizontal_jet c e 0 sg

end
end Ericksen.OneTwist
