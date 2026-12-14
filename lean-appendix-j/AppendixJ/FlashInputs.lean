import AppendixJ.FlashPaths

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Minus.Sparse (mon)
abbrev U := Polynomial ℂ
abbrev Vector := Fin 17 → ℂ
def allVars (z : Vector) : Vars := fun n => z (Fin.ofNat' 17 n)
def freeVars (y : Axial.Y) : Vars := fun n =>
  if n < 10 then 1 else y (Fin.ofNat' 7 (n-10))

theorem free_monomial (y : Axial.Y) (k : ℕ) :
    mon (freeVars y) 17 k = Axial.monomial y k := by
  simp [mon,freeVars,Axial.monomial]

theorem key_value (z : Vector) (i : Fin 17) :
    mon (allVars z) 17 (64^(16-i.val)) = z i := by
  fin_cases i <;> norm_num [mon,allVars,Fin.ofNat']

theorem center_read (a : ℂ) (y : Vars) (i : Fin 17) :
    (center i).read a y = cylinderPoint a i := by
  simp only [Bag.read,center,cylinderPoint,cylinderPolynomials]
  split_ifs <;> simp [val,Bag.empty,Ratio.read,w1,Form.read,mon]

theorem target_read (a : ℂ) (y : Axial.Y) (t : Axial.Terms) :
    (target t).read a (freeVars y) = -Axial.read a (Axial.monomial y) t := by
  induction t with
  | nil => simp [target,Axial.read,Bag.read,val]
  | cons z t ih =>
    rcases z with ⟨k,w⟩
    simp only [target,Bag.read,List.map_cons,val,free_monomial,Ratio.read,Form.read,pow_zero,
      div_one,Axial.read] at ih ⊢
    rw [ih]; ring

def cutValue (z : Vector) (i : Fin 17) := if i = 0 ∨ i = 1 ∨ i = 4 then 0 else z i
def shift (a : ℂ) (z : Axial.Path) (i : Fin 17) : U := z i + Polynomial.C (cylinderPoint a i)
def ray (z : Vector) : Axial.Path := fun i => Polynomial.C (cutValue z i)*Polynomial.X

theorem start_ok (a : ℂ) (z : Vector) (i : Fin 17) :
    Represents a (allVars z) (start i) (shift a (ray z) i) := by
  intro d _
  match d with
  | 0 => simp [shift,ray,Polynomial.coeff_mul_X,start,center_read]
  | 1 =>
    simp only [start,shift,ray,Polynomial.coeff_add,Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,
      Polynomial.coeff_C,cutValue]
    split_ifs <;> first | contradiction | simp [coord,Bag.empty,Bag.read,val,Ratio.read,w1,Form.read,key_value]
  | n+2 =>
    simp [start,Bag.empty,Bag.read,val,shift,ray,Polynomial.coeff_mul_X,Polynomial.coeff_C]

def arc (a : ℂ) (y : Axial.Y) (v w : Fin 17 → Bag) : Axial.Path :=
  Polar.arc (fun i => (v i).read a (freeVars y)) (fun i => (w i).read a (freeVars y))

def line (a : ℂ) (y : Axial.Y) := arc a y linear (fun _ => Bag.empty)
def pt (x t : ℂ) : Axial.Y := ![x,0,0,0,0,0,t]
def lifted (a x t : ℂ) := arc a (pt x t) plane bend

theorem line_ok (a : ℂ) (y : Axial.Y) (i : Fin 17) :
    Represents a (freeVars y) (onLine i) (shift a (line a y) i) := by
  intro d _
  match d with
  | 0 => simp [onLine,shift,line,arc,Polar.arc,center_read]
  | 1 => simp [onLine,shift,line,arc,Polar.arc]
  | n+2 => simp [onLine,shift,line,arc,Polar.arc,Bag.empty,Bag.read,val,Polynomial.coeff_C]

theorem plane_ok (a x t : ℂ) (i : Fin 17) :
    Represents a (freeVars (pt x t)) (onPlane i) (shift a (lifted a x t) i) := by
  intro d _
  match d with
  | 0 => simp [onPlane,shift,lifted,arc,Polar.arc,center_read]
  | 1 => simp [onPlane,shift,lifted,arc,Polar.arc]
  | 2 => simp [onPlane,shift,lifted,arc,Polar.arc]
  | n+3 =>
    simp [onPlane,shift,lifted,arc,Polar.arc,Bag.empty,Bag.read,val,Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow]

end
end Ericksen.AppendixJ.Collision
