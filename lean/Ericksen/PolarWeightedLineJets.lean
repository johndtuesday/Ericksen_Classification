import Ericksen.MarkedPolarProjectorAlignment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics

/-- A family of scalar line germs with a common value bound of order w
and first derivative bound of order w after multiplication by r. The top
filter imposes both estimates at every index. -/
structure PoleLineJet {I : Type*} (r w : I→ℝ) (f : I→ℝ→ℝ) : Prop where
  regular : ∀ i,DifferentiableAt ℝ (f i) 0
  values : (fun i=>f i 0) =O[⊤] w
  rates : (fun i=>r i*deriv (f i) 0) =O[⊤] w

/-- Changing each representative on its own germ preserves uniform bounds. -/
theorem pole_line_jet_congr {I : Type*} {r w : I→ℝ} {f g : I→ℝ→ℝ}
    (F : PoleLineJet r w f) (eq : ∀ i,f i =ᶠ[𝓝 0] g i) : PoleLineJet r w g :=
  ⟨fun i=>(F.regular i).congr_of_eventuallyEq (eq i).symm,
    F.values.congr_left fun i=>(eq i).self_of_nhds,
    F.rates.congr_left fun i=>by rw [(eq i).deriv_eq]⟩

/-- Constants have bounded jets at any derivative scale. -/
theorem pole_line_jet_const {I : Type*} (r : I→ℝ) (a : ℝ) :
    PoleLineJet r 1 (fun _ _=>a) := by
  refine ⟨fun _=>differentiableAt_const _,isBigO_const_one ..,?_⟩
  simpa only [deriv_const,mul_zero] using (isBigO_zero (l:=⊤) (g:=(1:I→ℝ)) (E':=ℝ))

/-- Addition preserves both uniform bounds with a common weight. -/
theorem pole_line_jet_add {I : Type*} {r w : I→ℝ} {f g : I→ℝ→ℝ}
    (F : PoleLineJet r w f) (G : PoleLineJet r w g) : PoleLineJet r w (f+g) := by
  refine ⟨fun i=>(F.regular i).add (G.regular i),F.values.add G.values,?_⟩
  exact (F.rates.add G.rates).congr_left fun i=>by
    change _=r i*deriv (fun t=>f i t+g i t) 0;rw [deriv_add (F.regular i) (G.regular i),mul_add]

/-- Negating a scalar reading preserves both bounds. -/
theorem pole_line_jet_neg {I : Type*} {r w : I→ℝ} {f : I→ℝ→ℝ}
    (F : PoleLineJet r w f) : PoleLineJet r w (-f) := by
  refine ⟨fun i=>(F.regular i).neg,F.values.neg_left,?_⟩
  exact F.rates.neg_left.congr_left fun i=>by change -(r i*deriv (f i) 0)=r i*deriv (fun t=> -f i t) 0;rw [((F.regular i).hasDerivAt.neg).deriv,mul_neg]

/-- In the product rule it is enough to control each radius-weighted
derivative separately. The value weights multiply. -/
theorem pole_line_jet_mul {I : Type*} {r u w : I→ℝ} {f g : I→ℝ→ℝ}
    (F : PoleLineJet r u f) (G : PoleLineJet r w g) : PoleLineJet r (u*w) (f*g) := by
  refine ⟨fun i=>(F.regular i).mul (G.regular i),F.values.mul G.values,?_⟩
  exact ((F.rates.mul G.values).add (F.values.mul G.rates)).congr_left fun i=>by
    change (r i*deriv (f i) 0)*g i 0+f i 0*(r i*deriv (g i) 0)=r i*deriv (fun t=>f i t*g i t) 0
    rw [deriv_mul (F.regular i) (G.regular i)];ring

/-- Products of two bounded readings at one derivative scale. -/
theorem pole_line_jet_mul_unit {I : Type*} {r : I→ℝ} {f g : I→ℝ→ℝ}
    (F : PoleLineJet r 1 f) (G : PoleLineJet r 1 g) : PoleLineJet r 1 (f*g) := by
  simpa only [one_mul] using pole_line_jet_mul F G

/-- A coarse bounded factor times a small reading retains the small
value and a bounded unscaled derivative. -/
theorem pole_line_jet_mul_small {I : Type*} {r : I→ℝ} {f g : I→ℝ→ℝ}
    (F : PoleLineJet r 1 f) (G : PoleLineJet r r g) : PoleLineJet r r (f*g) := by
  simpa only [one_mul] using pole_line_jet_mul F G

/-- Any value weight can be used in the finite sum, including the
empty sum. Each summand has the same physical derivative scale. -/
theorem pole_line_jet_sum {I J : Type*} {r w : I→ℝ} (s : Finset J) (f : J→I→ℝ→ℝ)
    (H : ∀ j∈s,PoleLineJet r w (f j)) : PoleLineJet r w (∑ j∈s,f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _=>differentiableAt_const _,isBigO_zero w ⊤,?_⟩
    change (fun i=>r i*deriv (fun _ : ℝ=>(0:ℝ)) 0) =O[⊤] w
    simpa only [deriv_const,mul_zero] using (isBigO_zero (l:=⊤) (g:=w) (E':=ℝ))
  | @insert a s outside ih =>
    rw [Finset.sum_insert outside];exact pole_line_jet_add (H _ (Finset.mem_insert_self ..))
      (ih fun j h=>H j (Finset.mem_insert_of_mem h))

end
end Ericksen.Plane.Dilation
