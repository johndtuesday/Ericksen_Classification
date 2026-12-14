import AppendixJ.NormalRemainder

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

local notation "Q" => Poly 7
local notation "J" => Section.vars 7

/-- Apply one correction with the Jacobian at the cylinder. -/
def improve (s u : ℝ) (a : ℂ) (v : Fin 7 → Fin 7 → ℂ) (Z : Fin 17 → Q) : Fin 17 → Q :=
  Z - repair v (values s u a Z)

structure Accuracy (s u : ℝ) (a : ℂ) (Z : Fin 17 → Q) (n : ℕ) : Prop where
  free : Z ∘ collisionSlots.free = X
  cut : onCut Z
  close : ∀ i, Z i - tangent s u a i ∈ J^2
  order : ∀ j, values s u a Z j ∈ J^n

variable {s u : ℝ} {a : ℂ} {Z : Fin 17 → Q} {v : Fin 7 → Fin 7 → ℂ} {n : ℕ}

theorem initial (c : Chart s u a) : Accuracy s u a (tangent s u a) 2 :=
  ⟨funext (free_tangent _ _ _),tangent_cut _ _ _,by simp,tangent_order c⟩

theorem Accuracy.center (h : Accuracy s u a Z n) (i) : Z i ∈ J := by
  have l : J^2 ≤ J := by rw [pow_two]; exact Ideal.mul_le_left
  simpa using (J).add_mem (l (h.close i)) (centered s u a i)

theorem improved_linear (Z : Fin 17 → Q) (iv : IsInverse s u a v) :
    panel s u a (improve s u a v Z) = panel s u a Z - values s u a Z := by
  rw [improve,map_sub,panel_repair iv]

theorem gain_step (c : Chart s u a) (iv : IsInverse s u a v)
    (h : Accuracy s u a Z n) (hn : 2 ≤ n) : Accuracy s u a (improve s u a v Z) (n+1) := by
  let W := improve s u a v Z
  have close (i) : W i - Z i ∈ J^n := by
    simp only [W,improve,Pi.sub_apply,sub_right_comm (Z i),sub_self,zero_sub,
      Ideal.neg_mem_iff]
    exact repair_mem v h.order i
  have cut : onCut W := by
    obtain ⟨e0,e1,e4⟩ := h.cut
    exact ⟨by simp [W,improve,e0,repair_cut v _ (j:=0) (by simp)],
      by simp [W,improve,e1,repair_cut v _ (j:=1) (by simp)],
      by simp [W,improve,e4,repair_cut v _ (j:=4) (by simp)]⟩
  have near (i) : W i - tangent s u a i ∈ J^2 := by
    simpa only [sub_add_sub_cancel] using
      (J^2).add_mem (Ideal.pow_le_pow_right hn (close i)) (h.close i)
  have hw (i) : W i ∈ J := by
    have l : J^2 ≤ J := by rw [pow_two]; exact Ideal.mul_le_left
    simpa using (J).add_mem (l (near i)) (centered s u a i)
  refine ⟨?_,cut,near,?_⟩
  · funext i
    rw [Function.comp_apply,improve,Pi.sub_apply,repair_free,sub_zero]
    exact congrFun h.free i
  · intro j
    have g := small_gain cut h.cut hw h.center close
      (show rest s u a j ∈ small from full_trace c.spec j)
    rw [rest_eq,rest_eq,show panel s u a W = _ from improved_linear Z iv,Pi.sub_apply] at g
    have e : values s u a W j - (panel s u a Z j - values s u a Z j) -
        (values s u a Z j - panel s u a Z j) = values s u a W j := by abel
    rw [e] at g
    exact g

theorem Accuracy.raw_order (h : Accuracy s u a Z n) (c : Chart s u a) (i) :
    bind₁ Z (raw s u a (selected i)) ∈ J^n :=
  ((J^n).unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr (weights_ne c i)).map C)).mp (h.order i)

theorem corrected_graph (c : Chart s u a) (iv : IsInverse s u a v) :
    Approx s u a (improve s u a v (tangent s u a)) := by
  have g := gain_step c iv (initial c) le_rfl
  exact ⟨g.free,g.close,g.cut.1,g.cut.2.1,g.cut.2.2,g.raw_order c⟩

/-- Every finite order is reached with the same seven equations.
This statement makes no convergence assumption. -/
theorem every_order (c : Chart s u a) (iv : IsInverse s u a v) (k : ℕ) :
    Accuracy s u a ((improve s u a v)^[k] (tangent s u a)) (2+k) := by
  induction k with
  | zero => exact initial c
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gain_step c iv ih (Nat.le_add_right 2 k)

end
end Ericksen.AppendixJ.Normal
