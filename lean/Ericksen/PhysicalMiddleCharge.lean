import Ericksen.UniformWorkRatios
import Ericksen.NetPoleParallelLapse
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- In the paper's decreasing order for the inverse weights, both outer
charge coefficients are strictly positive. -/
theorem ordered_work_gaps {d : V} (lo : d 2<d 1) (hi : d 1<d 0) :
    0<netWorkLambda d ∧ 0<1-netWorkLambda d := by
  unfold netWorkLambda
  have gap:=sub_pos.mpr (lo.trans hi)
  exact ⟨div_pos (sub_pos.mpr lo) gap,sub_pos.mpr ((div_lt_one gap).mpr (by linarith))⟩

/-- Full coupling and nonzero marked speeds imply both strict outer
charge inequalities in the paper's order. -/
theorem physical_outer_work_charges {d : V} (lo : d 2<d 1) (hi : d 1<d 0)
    (L : Fin 3 → V → ℝ) (X : V → V) (y : V)
    (coupled : ∀ i j,i≠j → netD L i (L j) y≠0) (speed : ∀ i,netSpeed L X i y≠0) :
    let J:=netWorkCharges (netWorkLambda d) (netOrderedWorks L X y)
    0<J 0 ∧ 0<J 2 := by
  obtain ⟨hq,hj⟩:=ordered_work_gaps lo hi
  have nz (i j : Fin 3) (h : i≠j) : netSimilarityWork L X i j y≠0:=mul_ne_zero (coupled i j h) (speed j)
  change 0<(1-netWorkLambda d)*(netSimilarityWork L X 1 0 y)^2+(netSimilarityWork L X 2 0 y)^2 ∧
    0<(netSimilarityWork L X 0 2 y)^2+netWorkLambda d*(netSimilarityWork L X 1 2 y)^2
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos hj (sq_pos_of_ne_zero (nz 1 0 (by decide)))) (sq_nonneg _),
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (nz 0 2 (by decide))) (mul_nonneg hq.le (sq_nonneg _))⟩

/-- The signed squared leaf-gradient at the middle inverse-weight pole.
The equality is multiplied through by the middle speed squared and thus
continues to hold even at a zero of that speed. -/
theorem middle_lapse_charge_identity {d : V} (inj : Function.Injective d) (L : Fin 3 → V → ℝ)
    (X : V → V) (y : V) (reg : DifferentiableAt ℝ (L 1) y) :
    netLapseNorm L (fun i=>d i-d 1) 1 0 2 y*(netSpeed L X 1 y)^2 =
      (d 0-d 1)*(netLapse L 1 y)^2*netWorkCharges (netWorkLambda d) (netOrderedWorks L X y) 1 := by
  obtain ⟨_,_,_,_,quot⟩:=net_work_gaps inj
  have gap:=sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠1))
  unfold netLapseNorm netLapseForm
  rw [net_lapse_first 0 1 reg,net_lapse_first 2 1 reg]
  simp [netWorkCharges,netOrderedWorks,netSimilarityWork,quot]
  field_simp [gap]
  ring

/-- For nonzero middle speed the paper's middle charge vanishes exactly
when the signed leaf-gradient square at the middle pole vanishes. -/
theorem middle_charge_iff_null_lapse {d : V} (inj : Function.Injective d) (L : Fin 3 → V → ℝ)
    (X : V → V) (y : V) (reg : DifferentiableAt ℝ (L 1) y) (speed : netSpeed L X 1 y≠0) :
    netWorkCharges (netWorkLambda d) (netOrderedWorks L X y) 1=0 ↔
      netLapseNorm L (fun i=>d i-d 1) 1 0 2 y=0 := by
  have eq:=middle_lapse_charge_identity inj L X y reg
  have gap:=sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠1))
  have hl : netLapse L 1 y≠0:=Real.exp_ne_zero _
  constructor
  · intro h;rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero 2 speed)
  · intro h;rw [h,zero_mul] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero gap (pow_ne_zero 2 hl))

/-- Under full coupling the middle-pole null branch has a nonzero lapse
differential in both leaf coordinates, even though its signed square is zero. -/
theorem coupled_null_middle_lapse {d : V} (inj : Function.Injective d) (L : Fin 3 → V → ℝ)
    (X : V → V) (y : V) (reg : DifferentiableAt ℝ (L 1) y) (speed : netSpeed L X 1 y≠0)
    (coupled : ∀ i j,i≠j → netD L i (L j) y≠0)
    (null : netWorkCharges (netWorkLambda d) (netOrderedWorks L X y) 1=0) :
    netLapseNorm L (fun i=>d i-d 1) 1 0 2 y=0 ∧ netLapseForm L 1 0 y≠0 ∧ netLapseForm L 1 2 y≠0 := by
  have diff (i : Fin 3) (ne : i≠1) : netLapseForm L 1 i y≠0 := by
    rw [netLapseForm,net_lapse_first i 1 reg]
    exact mul_ne_zero (Real.exp_ne_zero _) (coupled i 1 ne)
  exact ⟨(middle_charge_iff_null_lapse inj L X y reg speed).mp null,diff 0 (by decide),diff 2 (by decide)⟩
end
end Ericksen.OneTwist
