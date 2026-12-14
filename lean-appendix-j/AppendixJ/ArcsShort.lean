import AppendixJ.ArcsData

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-! Read the lower order of a pair first. If it vanishes, the expensive
higher order of the other factor is unnecessary. The validity flag
of the zero factor must still be retained. -/
namespace Short

def mix (p q : Bag) :=
  if p.data.isEmpty then p else if q.data.isEmpty then q else Fast.mix p q

def term (p q : Coeffs) (i j : ℕ) :=
  if i ≤ j then mix (p i) (q j) else mix (q j) (p i)

def sum (p q : Coeffs) (n : ℕ) : ℕ → Bag :=
  Nat.rec (motive := fun _ => Bag) Bag.empty (fun i c => c.add (term p q i (n-i)))

def run (x : Fin 17 → Coeffs) : Expr → Coeffs :=
  Expr.rec (motive := fun _ => Coeffs) x (fun _ => Bag.empty)
    (fun _ _ p q n => (p n).add (q n))
    (fun _ _ p q n => sum p q n (n+1))
    (fun w _ p n => ⟨(p n).ok,Fast.byScale w (p n).data⟩)
    (fun _ p n => ⟨(p n).ok,Fast.clean (p n).data⟩)

variable {v : Vars} {p q : Bag} {r t : ℂ}

theorem zero {x : Bag} (h : x.data.isEmpty = true) : x.read a v = 0 := by
  simp [Bag.read,List.isEmpty_iff.mp h,val]

theorem valid (hp : Bag.Gives a v p r) (hq : Bag.Gives a v q t) :
    Bag.Gives a v (mix p q) (r*t) := by
  unfold mix
  split
  · rename_i h
    intro ok
    rw [← hp ok,zero h,zero_mul]
  split
  · rename_i h
    intro ok
    rw [← hq ok,zero h,mul_zero]
  simpa only [Fast.mix,Fast.byProd_eq,Bag.mul] using hp.mul hq

theorem times {p q : Coeffs} {z t : Polynomial ℂ}
    (hp : Represents a v p z) (hq : Represents a v q t) :
    Represents a v (fun n => sum p q n (n+1)) (z*t) := by
  intro n
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  suffices ∀ k, Bag.Gives a v (sum p q n k)
      (∑ i ∈ Finset.range k, z.coeff i * t.coeff (n-i)) from this (n+1)
  intro k
  induction k with
  | zero => simpa [sum] using Bag.gives_empty (a:=a) (y:=v)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    apply Bag.Gives.add ih
    unfold term
    split
    · exact valid (hp k) (hq _)
    · rw [mul_comm]; exact valid (hq _) (hp k)

theorem sound (h : Regular a) {x : Fin 17 → Coeffs} {w : Axial.Path}
    (hx : ∀ i, Represents a v (x i) (w i)) (e : Expr) :
    Represents a v (run x e) (aeval w (e.realize a)) := by
  induction e with
  | x i => rw [Expr.realize,aeval_X]; exact hx i
  | zero => intro n; rw [Expr.realize,map_zero,Polynomial.coeff_zero]; exact Bag.gives_empty
  | add p q ih jh =>
    intro n
    rw [Expr.realize,map_add,Polynomial.coeff_add]
    exact (ih n).add (jh n)
  | mul p q ih jh =>
    rw [Expr.realize,map_mul]
    exact times ih jh
  | scale c p ih =>
    intro n
    rw [Expr.realize,map_smul,Polynomial.coeff_smul,smul_eq_mul]
    simpa only [run,Fast.byScale_eq,Bag.scale] using (ih n).scale c
  | save p ih =>
    intro n
    simpa only [run,Fast.clean_eq,Bag.trim,Expr.realize] using (ih n).trim h
end Short

def check (z : Fin 17 → Coeffs) (e : Expr) (n : ℕ) := (Short.run z e n).check

def test (z : Fin 17 → Coeffs) (d : ℕ) (e : Expr) (r : Axial.Source) (v : Axial.Terms) : Bool :=
  (((Short.run z e d).scale ⟨r.scale,0⟩).add (target v)).check

end
end Ericksen.AppendixJ.ArcJet
