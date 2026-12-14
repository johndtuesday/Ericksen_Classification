import Ericksen.RadialMomentFormula

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "EndR" => E →L[ℝ] E

theorem slotWeight_exact {n : ℕ} (s : Finset (Fin n)) :
    (∑ i,slotWeight s i)=-(n:ℝ)-sᶜ.card := by
  classical
  have en : Finset.univ.filter (fun i => i∉s)=sᶜ := by ext; simp
  have a : (s.card:ℝ)+sᶜ.card=n := by exact_mod_cast (by simp : s.card+sᶜ.card=n)
  simp [slotWeight,Finset.sum_ite,en]
  linarith

/-- Sum of the norms of the three spectral projections in the actual tangent norm. -/
def radialProjectionBound (A : EndR) : ℝ := ‖fastPart A‖+‖slowPart A‖+‖growingPart A‖

theorem radialProjectionBound_nonneg (A : EndR) : 0≤radialProjectionBound A := by
  unfold radialProjectionBound; positivity

set_option maxHeartbeats 1600000 in
theorem stableInverse_three_moments (A : EndR) (k : ℕ) (H : stableDomain A [×(k+3)]→L[ℝ] E) :
    stablePolynomialInverse A H =
      -((fastPart A).compContinuousMultilinearMap (radialMoment A H k)
        +(slowPart A).compContinuousMultilinearMap (radialMoment A H (k+1))
        +(growingPart A).compContinuousMultilinearMap (radialMoment A H (k+3))) := by
  ext v
  simp only [stablePolynomialInverse,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.neg_apply,
    ContinuousMultilinearMap.add_apply,ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,
    radialMoment,map_sum,ContinuousMultilinearMap.smul_apply,map_smul,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [radialResolvent,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,slotWeight_exact,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have f : -((k:ℝ)+3)-sᶜ.card+2 = -((k:ℝ)+sᶜ.card+1) := by ring
  have d : -((k:ℝ)+3)-sᶜ.card+1 = -(((k:ℝ)+1)+sᶜ.card+1) := by ring
  have g : -((k:ℝ)+3)-sᶜ.card-1 = -(((k:ℝ)+3)+sᶜ.card+1) := by ring
  rw [f,d,g,inv_neg,inv_neg,inv_neg,neg_smul,neg_smul,neg_smul]; abel

set_option maxHeartbeats 1600000 in
/-- The unseparated multilinear inverse has the same 1/(degree−2) bound as a pure
bidegree. This avoids charging a subset expansion at each inductive step. -/
theorem stablePolynomialInverse_bound [CompleteSpace E] (A : EndR) (k : ℕ)
    (H : stableDomain A [×(k+3)]→L[ℝ] E) :
    ‖stablePolynomialInverse A H‖ ≤ (radialProjectionBound A/((k:ℝ)+1))*‖H‖ := by
  have part (P : EndR) (e : ℕ) (he : k≤e) :
      ‖P.compContinuousMultilinearMap (radialMoment A H e)‖≤(‖P‖/((k:ℝ)+1))*‖H‖ := by
    have b : ((e:ℝ)+1)⁻¹≤((k:ℝ)+1)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ he)
    calc
      _ ≤ _ := P.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖P‖*(((e:ℝ)+1)⁻¹*‖H‖) := by gcongr; exact radialMoment_norm A H e
      _ ≤ ‖P‖*(((k:ℝ)+1)⁻¹*‖H‖) := by gcongr
      _ = _ := by ring
  let f := (fastPart A).compContinuousMultilinearMap (radialMoment A H k)
  let s := (slowPart A).compContinuousMultilinearMap (radialMoment A H (k+1))
  let g := (growingPart A).compContinuousMultilinearMap (radialMoment A H (k+3))
  rw [show stablePolynomialInverse A H= -(f+s+g) from stableInverse_three_moments A k H,@norm_neg (stableDomain A [×(k+3)]→L[ℝ] E) _]
  calc
    ‖f+s+g‖ ≤ ‖f+s‖+‖g‖ := norm_add_le (f+s) g
    _ ≤ (‖f‖+‖s‖)+‖g‖ := add_le_add_right (norm_add_le f s) ‖g‖
    _ ≤ (‖fastPart A‖/((k:ℝ)+1)*‖H‖+‖slowPart A‖/((k:ℝ)+1)*‖H‖)+‖growingPart A‖/((k:ℝ)+1)*‖H‖ :=
      add_le_add (add_le_add (part _ k le_rfl) (part _ (k+1) (by omega))) (part _ (k+3) (by omega))
    _ = _ := by unfold radialProjectionBound; ring
end
end Ericksen.Plane.CylinderModes
