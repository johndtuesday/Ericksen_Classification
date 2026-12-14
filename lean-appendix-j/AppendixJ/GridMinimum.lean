import Mathlib.Tactic

namespace Ericksen.AppendixJ

/-- The comparison inequality for a flag has three neighbors in the
two twist indices. A strict inequality excludes an interior minimum. -/
theorem grid_minimum (F : ℕ → ℕ → ℤ) (N M : ℕ)
    (edge : ∀ n m, n ≤ N → m ≤ M → n = 0 ∨ m = 0 ∨ n = N ∨ m = M → 0 ≤ F n m)
    (strict : ∀ n m, n+1 < N → m+1 < M →
      F (n+2) (m+2) + F n (m+1) + F (n+1) m < 3 * F (n+1) (m+1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ M) : 0 ≤ F i j := by
  let s := Finset.range (N+1) ×ˢ Finset.range (M+1)
  have mem (a b : ℕ) : (a,b) ∈ s ↔ a ≤ N ∧ b ≤ M := by simp [s,Nat.lt_succ_iff]
  have hit := (mem i j).mpr ⟨hi,hj⟩
  obtain ⟨⟨a,b⟩,h,low⟩ := Finset.exists_min_image s (fun p => F p.1 p.2) ⟨_,hit⟩
  have cmp (x y : ℕ) (hx : x ≤ N) (hy : y ≤ M) : F a b ≤ F x y :=
    low _ ((mem x y).mpr ⟨hx,hy⟩)
  obtain ⟨ha,hb⟩ := (mem a b).mp h
  apply le_trans _ (cmp i j hi hj)
  by_cases e : a = 0 ∨ b = 0 ∨ a = N ∨ b = M
  · exact edge a b ha hb e
  cases a with
  | zero => simp at e
  | succ n =>
    cases b with
    | zero => simp at e
    | succ m =>
      have u := strict n m (by omega) (by omega)
      have v := cmp (n+2) (m+2) (by omega) (by omega)
      have w := cmp n (m+1) (by omega) (by omega)
      have z := cmp (n+1) m (by omega) (by omega)
      omega

def GridBound (H : ℕ → ℕ → ℤ) : Prop :=
  ∀ n m, H (n+2) (m+2) + H n (m+1) + H (n+1) m ≤ 3 * H (n+1) (m+1)

def gridBarrier (A B D M x y : ℤ) :=
  M * ((A-1)*x^2 + (B+2*D)*x*y) - 2*D*x*y^2

theorem grid_barrier_difference (A B D M x y : ℤ) :
    gridBarrier A B D M (x+1) (y+1) + gridBarrier A B D M (x-1) y +
    gridBarrier A B D M x (y-1) - 3*gridBarrier A B D M x y =
      M*(2*(A-1)+B+2*D) - 2*D*(2*x+2*y+1) := by
  unfold gridBarrier
  ring

end Ericksen.AppendixJ
