import AppendixJ.RadixTable

namespace Ericksen.AppendixJ.Radix
open Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Start with the evaluated matrix and adjoin the identity on its
right. Only the first fourteen rows are read. -/
def initial (i j : ℕ) : ℤ :=
  if j < 14 then numbers (Fin.ofNat' 14 i) (Fin.ofNat' 14 j)
  else if j == i+14 then 1 else 0

/-- Fraction-free elimination is used to propose the multipliers.
Correctness will follow by checking their products directly. -/
def stage : ℕ → ℤ × (ℕ → ℕ → ℤ)
  | 0 => (1,initial)
  | k+1 =>
    let (d,m) := stage k
    let p := m k k
    (p,fun i j => (p * m i j - m i k * m k j).tdiv d)

def pivot (i : Fin 15) : ℤ := (stage i.val).1

def multiplier (i j : Fin 14) : ℤ := (stage i.val).2 i.val (j.val+14)

def dot : {n : ℕ} → (Fin n → ℤ) → (Fin n → ℤ) → ℤ
  | 0, _, _ => 0
  | _+1, f, g => f 0 * g 0 + dot (f ∘ Fin.succ) (g ∘ Fin.succ)

theorem dot_eq {n : ℕ} (f g : Fin n → ℤ) :
    dot f g = ∑ i, f i * g i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,Fin.sum_univ_succ]
    rfl

def products (i : Fin 14) : Prop :=
  ∀ j : Fin 14, j ≤ i →
    dot (multiplier i) (fun k => numbers k j) =
      if j = i then pivot i.succ else 0

end
end Ericksen.AppendixJ.Radix
