import Ericksen.RadialResonantProjection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

/-- Differentiating an ordered multilinear reading with eigenvector inputs adds their weights.
Neither permutation symmetry nor a basis of any weight space is needed. -/
theorem slot_weight_derivative {n : ℕ} (H : D [×n]→L[ℝ] E) (g : Fin n → D →L[ℝ] D)
    (L : D →L[ℝ] D) (w : Fin n → ℝ) (v : D) (hg : ∀ i,g i (L v)=w i • g i v) :
    fderiv ℝ (fun u => H fun i => g i u) v (L v)=(∑ i,w i) • H (fun i => g i v) := by
  have h := HasFDerivAt.multilinear_comp H (fun i => (g i).hasFDerivAt (x:=v))
  rw [h.fderiv,ContinuousLinearMap.sum_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.comp_apply,hg,map_smul]
  change _ • H (Function.update (fun j => g j v) i (g i v))=_
  simp

def slotInput (A : EndR) {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    stableDomain A →L[ℝ] stableDomain A :=
  if i∈s then (ContinuousLinearMap.fst ℝ _ _).prod 0 else (0 : stableDomain A →L[ℝ] slowSpace A).prod (ContinuousLinearMap.snd ℝ _ _)

def slotWeight {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℝ := if i∈s then -1 else -2

theorem slotInput_rate (A : EndR) {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (v : stableDomain A) :
    slotInput A s i (stableLinearRate A v)=slotWeight s i • slotInput A s i v := by
  by_cases h : i∈s <;> simp [slotInput,slotWeight,h,stableLinearRate]

theorem slotWeight_sum_le {n : ℕ} (s : Finset (Fin n)) : (∑ i,slotWeight s i)≤-(n:ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (-1:ℝ) := Finset.sum_le_sum fun i _ => by unfold slotWeight; split <;> norm_num
    _ = _ := by simp

def slotTensor (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E) (s : Finset (Fin n)) :=
  H.compContinuousLinearMap (slotInput A s)

theorem slotTensor_expansion (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E) (v : stableDomain A) :
    (∑ s : Finset (Fin n),slotTensor A H s (fun _ => v))=H (fun _ => v) := by
  let x : Fin n → stableDomain A := fun _ => (v.1,0)
  let y : Fin n → stableDomain A := fun _ => (0,v.2)
  have eq : x+y=(fun _ => v) := by ext i <;> simp [x,y]
  have h := H.toMultilinearMap.map_add_univ x y
  rw [eq] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h.symm
  intro s _
  change H (fun i => slotInput A s i v)=H (s.piecewise x y)
  congr 1; funext i; by_cases hi : i∈s <;> simp [slotInput,hi,x,y,Finset.piecewise]

/-- Right inverse on the space of actual homogeneous polynomial sources of degree n.
Ordered slots let the formula work for nonsymmetric multilinear representatives. -/
def stablePolynomialInverse (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E) :
    stableDomain A [×n]→L[ℝ] E :=
  ∑ s : Finset (Fin n),(radialResolvent A (∑ i,slotWeight s i)).compContinuousMultilinearMap (slotTensor A H s)

theorem stable_polynomial_homological (A : EndR) (split : radialSplit A) {n : ℕ} (degree : 3≤n)
    (H : stableDomain A [×n]→L[ℝ] E) (v : stableDomain A) :
    let U := fun u => stablePolynomialInverse A H (fun _ => u)
    fderiv ℝ U v (stableLinearRate A v)-A (U v)=H (fun _ => v) := by
  classical
  let T := fun (s : Finset (Fin n)) (u : stableDomain A) => H (fun i => slotInput A s i u)
  let W := fun s : Finset (Fin n) => ∑ i,slotWeight s i
  let K := fun s : Finset (Fin n) => radialResolvent A (W s)
  let D₁ := fun s : Finset (Fin n) => fderiv ℝ (T s) v
  have dh (s : Finset (Fin n)) : HasFDerivAt (T s) (D₁ s) v :=
    (HasFDerivAt.multilinear_comp H fun i => (slotInput A s i).hasFDerivAt (x:=v)).differentiableAt.hasFDerivAt
  have ht (s : Finset (Fin n)) : D₁ s (stableLinearRate A v)=W s • T s v :=
    slot_weight_derivative H _ _ _ v fun i => slotInput_rate A s i v
  have eq (u : stableDomain A) : stablePolynomialInverse A H (fun _ => u)=∑ s,K s (T s u) := by
    simp only [stablePolynomialInverse,ContinuousMultilinearMap.sum_apply]; rfl
  intro U
  have der : HasFDerivAt U (∑ s,(K s).comp (D₁ s)) v := by
    simpa only [U,eq] using HasFDerivAt.sum (u:=Finset.univ) (fun s _ => (K s).hasFDerivAt.comp v (dh s))
  rw [der.fderiv,ContinuousLinearMap.sum_apply,show U v=∑ s,K s (T s v) from eq v,map_sum,←Finset.sum_sub_distrib,
    ←slotTensor_expansion A H v]
  apply Finset.sum_congr rfl
  intro s _
  have b : W s≤-(n:ℝ) := slotWeight_sum_le s
  have lo : 3≤(n:ℝ) := by exact_mod_cast degree
  rw [ContinuousLinearMap.comp_apply,ht,map_smul]
  exact radial_resolvent_solves A split (by linarith : W s+2≠0) (by linarith) (by linarith) (T s v)

end
end Ericksen.Plane.CylinderModes
