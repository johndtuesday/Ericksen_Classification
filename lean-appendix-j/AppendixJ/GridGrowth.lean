import AppendixJ.GridBarrier

namespace Ericksen.AppendixJ
set_option maxHeartbeats 800000

theorem GridBound.scale {H : ℕ → ℕ → ℤ} (b : GridBound H) (c : ℤ) (hc : 0 ≤ c) :
    GridBound (fun x y => c * H x y) := by
  intro n m
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (b n m) hc]

/-- Repeated comparison gives an arbitrarily large lower bound at
(1,1) if the scale indices already have quadratic growth. -/
theorem GridBound.iterate {H : ℕ → ℕ → ℤ} (b : GridBound H)
    (low : ∀ x y : ℕ, (x:ℤ)^2 ≤ H x y) (d : ℕ) (hd : 1 ≤ d)
    (k : ℕ) (hk : k ≤ d^2) (x y : ℕ) :
    (17*(d:ℤ)^2-k)*(x:ℤ)^2+(k:ℤ)*d*x*y ≤ 17*(d:ℤ)^2*H x y := by
  induction k generalizing x y with
  | zero =>
    simpa using mul_le_mul_of_nonneg_left (low x y) (show 0 ≤ 17*(d:ℤ)^2 by positivity)
  | succ k ih =>
    have e : (k:ℤ) ≤ (d:ℤ)^2 := by exact_mod_cast (Nat.le_of_succ_le hk)
    have g := grid_gain (b.scale (17*(d:ℤ)^2) (by positivity)) (A := 17*(d:ℤ)^2-k)
      (B := (k:ℤ)*d) d hd (by linarith) (by positivity) (ih (by omega)) x y
    push_cast
    linarith only [g]

theorem GridBound.no_quadratic {H : ℕ → ℕ → ℤ} (b : GridBound H)
    (low : ∀ x y : ℕ, (x:ℤ)^2 ≤ H x y) : False := by
  let d := (17*H 1 1).toNat + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have ht : 17*H 1 1 < (d:ℤ) := by unfold d; omega
  have h := b.iterate low d hd (d^2) le_rfl 1 1
  push_cast at h
  have pos : 0 < (d:ℤ)^2 := by positivity
  linarith only [h,mul_lt_mul_of_pos_left ht pos,pos]

end Ericksen.AppendixJ
