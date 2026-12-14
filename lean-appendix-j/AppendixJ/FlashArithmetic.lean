import AppendixJ.FlashGather

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

open Minus.Sparse (mon small mon_add)

def scaled (c : Ratio) : Data → Data
  | [] => []
  | (i,w)::t => (i,c.mul w)::scaled c t

def row (i : ℕ) (c : Ratio) : Data → Data
  | [] => []
  | (j,v)::t => (i+j,c.mul v)::row i c t

def product (p : Data) (q : Data) : Data :=
  p.flatMap fun z => row z.1 z.2 q

def fits (p : Data) := p.all fun z => small 17 z.1

variable (a : ℂ) (y : Vars)
theorem val_join (p q : Data) : val a y (p++q) = val a y p + val a y q := by
  induction p with
  | nil => simp [val]
  | cons z p ih => rcases z with ⟨i,c⟩; simp only [List.cons_append,val,ih,add_assoc]
theorem val_scaled (c : Ratio) (p : Data) : val a y (scaled c p) = c.read a * val a y p := by
  induction p with
  | nil => simp [val,scaled]
  | cons z p ih =>
    rcases z with ⟨i,v⟩
    rw [scaled,val,val,Ratio.mul_read,ih]; ring
theorem val_row {i : ℕ} (hi : small 17 i = true) (c : Ratio) {p : Data} (hp : fits p = true) :
    val a y (row i c p) = c.read a * mon y 17 i * val a y p := by
  induction p with
  | nil => simp [val,row]
  | cons z p ih =>
    rcases z with ⟨j,v⟩
    simp only [fits,List.all_cons,Bool.and_eq_true] at hp
    rw [row,val,val,Ratio.mul_read,mon_add _ _ _ _ hi hp.1,ih hp.2]; ring
theorem val_product {p q : Data} (hp : fits p = true) (hq : fits q = true) :
    val a y (product p q) = val a y p * val a y q := by
  induction p with
  | nil => simp [product,val]
  | cons z p ih =>
    rcases z with ⟨i,v⟩
    simp only [fits,List.all_cons,Bool.and_eq_true] at hp
    rw [show product ((i,v)::p) q = row i v q ++ product p q from rfl,
      val_join,val_row _ _ hp.1 _ hq,ih hp.2,val]; ring

structure Bag where
  ok : Bool
  data : Data

namespace Bag
def read (p : Bag) := val a y p.data
def empty : Bag := ⟨true,[]⟩
def add (p q : Bag) : Bag := ⟨p.ok && q.ok,p.data ++ q.data⟩
def scale (c : Ratio) (p : Bag) : Bag := ⟨p.ok,scaled c p.data⟩
def mul (p q : Bag) : Bag :=
  ⟨p.ok && q.ok && fits p.data && fits q.data,product p.data q.data⟩
def trim (p : Bag) : Bag := ⟨p.ok,collect p.data⟩
def check (p : Bag) : Bool := p.ok && clear (load p.data .nil)

def Gives (p : Bag) (v : ℂ) := p.ok = true → p.read a y = v
variable {a : ℂ} {y : Vars} {p q : Bag} {v u : ℂ}

theorem gives_empty : Gives a y empty 0 := fun _ => rfl
theorem Gives.add (hp : Gives a y p v) (hq : Gives a y q u) :
    Gives a y (p.add q) (v+u) := by
  intro e
  simp only [Bag.add,Bool.and_eq_true] at e
  exact (val_join _ _ _ _).trans (congrArg₂ (·+·) (hp e.1) (hq e.2))

theorem Gives.scale (hp : Gives a y p v) (c : Ratio) :
    Gives a y (p.scale c) (c.read a*v) := by
  intro e
  exact (val_scaled a y _ _).trans (congrArg (c.read a * ·) (hp e))

theorem Gives.mul (hp : Gives a y p v) (hq : Gives a y q u) :
    Gives a y (p.mul q) (v*u) := by
  intro e
  simp only [Bag.mul,Bool.and_eq_true] at e
  exact (val_product _ _ e.1.2 e.2).trans (congrArg₂ (·*·) (hp e.1.1.1) (hq e.1.1.2))

theorem Gives.trim (h : Regular a) (hp : Gives a y p v) :
    Gives a y p.trim v := fun e => (collect_eq h y p.data).trans (hp e)
theorem Gives.zero (h : Regular a) (hp : Gives a y p v) (b : p.check = true) : v = 0 := by
  simp only [check,Bool.and_eq_true] at b
  exact (hp b.1).symm.trans (zero_eq h y b.2)
end Bag

end
end Ericksen.AppendixJ.Collision
