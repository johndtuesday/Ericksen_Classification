import AppendixJ.GridMinimum

namespace Ericksen.AppendixJ
set_option maxHeartbeats 900000

theorem grid_barrier_strict {A B D M x y : ℤ}
    (hd : 1 ≤ D) (hm : 1 ≤ M) (ha : 16*D^2 ≤ A) (hb : 0 ≤ B)
    (hx : x ≤ 2*D*M) (hy : y ≤ M) :
    0 < M*(2*(A-1)+B+2*D) - 2*D*(2*x+2*y+1) := by
  have h₁ : 2*x+2*y+1 ≤ 4*D*M+3*M := by linarith
  have h₂ : 2*D*(2*x+2*y+1) ≤ M*(8*D^2+6*D) := by
    convert mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*D by omega) using 1
    ring
  have h₃ : 8*D^2+6*D < 2*(A-1)+B+2*D := by nlinarith
  exact sub_pos.mpr (lt_of_le_of_lt h₂ (mul_lt_mul_of_pos_left h₃ (by omega)))

theorem grid_barrier_edge {A B D M x y : ℤ}
    (hd : 1 ≤ D) (hm : 1 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ M)
    (edge : x = 0 ∨ y = 0 ∨ x = 2*D*M ∨ y = M) :
    gridBarrier A B D M x y ≤ M*(A*x^2+B*x*y) := by
  have eq : M*(A*x^2+B*x*y) - gridBarrier A B D M x y =
      M*x^2 - 2*D*x*y*(M-y) := by unfold gridBarrier; ring
  apply sub_nonneg.mp
  rw [eq]
  rcases edge with rfl|rfl|rfl|rfl
  · simp
  · simp; positivity
  · have cmp : y * (M-y) ≤ M*M :=
      mul_le_mul h (by omega) (by omega) (by omega)
    convert mul_nonneg (show 0 ≤ 4*D^2*M by positivity) (sub_nonneg.mpr cmp) using 1
    ring
  · simp; positivity

/-- Trade one unit of the quadratic coefficient for D units of the
mixed coefficient, using a fresh finite rectangle at each point. -/
theorem grid_gain {H : ℕ → ℕ → ℤ} (bound : GridBound H) {A B : ℤ} (d : ℕ)
    (hd : 1 ≤ d) (ha : 16*(d:ℤ)^2 ≤ A) (hb : 0 ≤ B)
    (low : ∀ x y : ℕ, A*(x:ℤ)^2+B*x*y ≤ H x y) (i j : ℕ) :
    (A-1)*(i:ℤ)^2+(B+d)*i*j ≤ H i j := by
  let m := i+2*j+1
  let n := 2*d*m
  let U := gridBarrier A B d m
  let F := fun x y : ℕ => (m:ℤ)*H x y - U x y
  have hm : 1 ≤ m := by unfold m; omega
  have md : 1 ≤ (d:ℤ) := by omega
  have mm : 1 ≤ (m:ℤ) := by omega
  have edge (x y : ℕ) (_ : x ≤ n) (h : y ≤ m)
      (e : x = 0 ∨ y = 0 ∨ x = n ∨ y = m) : 0 ≤ F x y := by
    have e' : (x:ℤ) = 0 ∨ (y:ℤ) = 0 ∨ (x:ℤ) = 2*d*m ∨ (y:ℤ) = m := by
      unfold n at e
      exact_mod_cast e
    exact sub_nonneg.mpr ((grid_barrier_edge md mm (Int.natCast_nonneg x)
      (Int.natCast_nonneg y) (by omega) e').trans
      (mul_le_mul_of_nonneg_left (low x y) (by omega)))
  have strict (x y : ℕ) (hx : x+1 < n) (hy : y+1 < m) :
      F (x+2) (y+2) + F x (y+1) + F (x+1) y < 3 * F (x+1) (y+1) := by
    have xs : (x:ℤ)+1 ≤ 2*d*m := by unfold n at hx; exact_mod_cast hx.le
    have p := grid_barrier_strict md mm ha hb xs (show (y:ℤ)+1 ≤ m by omega)
    rw [← grid_barrier_difference,add_sub_cancel_right,add_sub_cancel_right,
      add_assoc (x:ℤ),add_assoc (y:ℤ),show (1:ℤ)+1=2 by rfl] at p
    have t := mul_le_mul_of_nonneg_left (bound x y) (show 0 ≤ (m:ℤ) by omega)
    unfold F U
    push_cast
    linarith only [t,p]
  have hi : i ≤ n := le_trans (show i ≤ m by unfold m; omega)
    (Nat.le_mul_of_pos_left _ (by omega))
  have u := sub_nonneg.mp (grid_minimum (j := j) F n m edge strict hi (by unfold m; omega))
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℤ) by omega)
  refine le_trans ?_ u
  unfold U gridBarrier
  have t : (2:ℤ)*j ≤ m := by unfold m; omega
  apply sub_nonneg.mp
  convert mul_nonneg (show 0 ≤ (d:ℤ)*i*j by positivity) (sub_nonneg.mpr t) using 1
  ring

end Ericksen.AppendixJ
