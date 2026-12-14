import AppendixJ.RadixUniqueness

namespace Ericksen.AppendixJ.Radix
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- A record of the arithmetic in each printed entry. The signs and
parentheses are kept so that the real interpretation can be compared
directly with the original matrix. -/
inductive Form
  | c : ℕ → Form
  | h | u
  | opp : Form → Form
  | add : Form → Form → Form
  | sub : Form → Form → Form
  | mul : Form → Form → Form
  | pow : Form → ℕ → Form

namespace Form

def read {R : Type} [CommRing R] (x y : R) : Form → R
  | c n => ↑n
  | h => x
  | u => y
  | opp f => -read x y f
  | add f g => read x y f + read x y g
  | sub f g => read x y f - read x y g
  | mul f g => read x y f * read x y g
  | pow f n => read x y f ^ n

def mass : Form → ℕ
  | c n => n
  | h | u => 1
  | opp f => mass f
  | add f g | sub f g => mass f + mass g
  | mul f g => mass f * mass g
  | pow f n => mass f ^ n

def degree : Form → ℕ
  | c _ | u => 0
  | h => 1
  | opp f => degree f
  | add f g | sub f g => max (degree f) (degree g)
  | mul f g => degree f + degree g
  | pow f n => degree f * n

theorem bound (f : Form) : Bound (fun x y => read x y f) f.mass f.degree := by
  induction f with
  | c n => simpa [read,mass,degree] using constant (n:ℤ)
  | h => simpa [read,mass,degree] using first
  | u => simpa [read,mass,degree] using second
  | opp f ih => simpa only [read,mass,degree] using ih.neg
  | add f g ih jh => simpa only [read,mass,degree] using ih.add jh
  | sub f g ih jh => simpa only [read,mass,degree] using ih.sub jh
  | mul f g ih jh => simpa only [read,mass,degree] using ih.mul jh
  | pow f n ih => simpa only [read,mass,degree] using ih.pow n

theorem cast (x y : ℤ) (f : Form) :
    ((read x y f : ℤ) : ℝ) = read (x:ℝ) (y:ℝ) f := by
  induction f <;> simp [read, *]

end Form

/-- One place per coefficient and 64 places per power of u. -/
def base : ℤ := 2^224
def outer : ℤ := base^64

end
end Ericksen.AppendixJ.Radix
