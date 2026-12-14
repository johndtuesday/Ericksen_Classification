import Ericksen.StableHomologicalPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset Set MeasureTheory
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

/-- Remove the common factor t from the stable dilation (t x,t² y). -/
def slowFastScale (A : EndR) (t : ℝ) (v : stableDomain A) : stableDomain A := (v.1,t • v.2)

theorem slowFastScale_norm (A : EndR) {t : ℝ} (ht : t∈Set.Icc 0 1) (v : stableDomain A) :
    ‖slowFastScale A t v‖≤‖v‖ := by
  change max ‖v.1‖ ‖t • v.2‖ ≤ max ‖v.1‖ ‖v.2‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact max_le_max_left _ (mul_le_of_le_one_left (norm_nonneg _) ht.2)

/-- Expansion in the slow and fast inputs. Every fast slot contributes exactly one power of t. -/
theorem scaled_slot_expansion (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E)
    (v : Fin n → stableDomain A) (t : ℝ) :
    H (fun i => slowFastScale A t (v i))=∑ s : Finset (Fin n), t^(sᶜ.card) • slotTensor A H s v := by
  classical
  let x : Fin n → stableDomain A := fun i => ((v i).1,0)
  let y : Fin n → stableDomain A := fun i => (0,t • (v i).2)
  have eq : x+y=(fun i => slowFastScale A t (v i)) := by ext i <;> simp [x,y,slowFastScale]
  have hs := H.toMultilinearMap.map_add_univ x y
  rw [eq] at hs
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro s _
  let c := fun i : Fin n => if i∈s then (1:ℝ) else t
  have vals : s.piecewise x y=(fun i => c i • slotInput A s i (v i)) := by
    funext i; by_cases hi : i∈s <;> simp [Finset.piecewise,c,x,y,slotInput,hi]
  rw [vals]
  change H (fun i => c i • slotInput A s i (v i))=_
  rw [H.map_smul_univ]
  have prod : (∏ i,c i)=t^(sᶜ.card) := by
    have en : Finset.univ.filter (fun i => i∉s)=sᶜ := by ext; simp
    simp [c,Finset.prod_ite,en]
  rw [prod]; rfl

def radialMoment (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E) (e : ℕ) :
    stableDomain A [×n]→L[ℝ] E :=
  ∑ s : Finset (Fin n), (((e:ℝ)+sᶜ.card+1)⁻¹) • slotTensor A H s

/-- The coefficientwise denominators are the moments of one contraction of the entire input. -/
theorem radialMoment_integral [CompleteSpace E] (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E)
    (e : ℕ) (v : Fin n → stableDomain A) :
    radialMoment A H e v=∫ t in (0:ℝ)..1, t^e • H (fun i => slowFastScale A t (v i)) := by
  classical
  simp_rw [scaled_slot_expansion,Finset.smul_sum,smul_smul,←pow_add]
  have it (s : Finset (Fin n)) : IntervalIntegrable (fun t : ℝ => t^(e+sᶜ.card) • slotTensor A H s v) volume 0 1 :=
    ((continuous_id.pow _).smul continuous_const).intervalIntegrable ..
  rw [intervalIntegral.integral_finset_sum (fun s _ => it s)]
  simp only [radialMoment,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,intervalIntegral.integral_smul_const,integral_pow]
  apply Finset.sum_congr rfl
  intro s _
  simp [Nat.cast_add,one_div]

theorem radialMoment_norm [CompleteSpace E] (A : EndR) {n : ℕ} (H : stableDomain A [×n]→L[ℝ] E) (e : ℕ) :
    ‖radialMoment A H e‖≤((e:ℝ)+1)⁻¹*‖H‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let K := ‖H‖ * ∏ i,‖v i‖
  have bound (t : ℝ) (ht : t∈Set.Icc 0 1) :
      ‖t^e • H (fun i => slowFastScale A t (v i))‖≤t^e*K := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1 _)
    apply (H.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => slowFastScale_norm A ht (v i))) (norm_nonneg _)
  rw [radialMoment_integral]
  calc
    _ ≤ |∫ t in (0:ℝ)..1,t^e*K| := intervalIntegral.norm_integral_le_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc (fun t ht => bound t (Set.Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)))) ((continuous_id.pow _).mul continuous_const |>.intervalIntegrable ..)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const,integral_pow]
      simp only [one_pow,Nat.cast_add,Nat.cast_one,zero_pow (Nat.succ_ne_zero _),sub_zero,one_div]
      rw [abs_of_nonneg (by dsimp [K]; positivity)]
      dsimp [K]; ring
end
end Ericksen.Plane.CylinderModes
