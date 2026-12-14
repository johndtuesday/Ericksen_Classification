import AppendixJ.MinusSparse
import AppendixJ.SectionLayouts
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Sparse
set_option maxHeartbeats 3400000
set_option maxRecDepth 8000
noncomputable section
local notation "Q" => MvPolynomial (Fin 7) ℂ

/-- false is the open part r ≠ 1, true is the geometric progression.
In both cases the free variables are in the order of J.7.3. -/
def layout (on : Bool) := if on then minusCollisionSection else minusSection

/-- Coefficients of the common numerator before either pair of cuts.
The variables are indexed in the original seventeen coordinates. -/
structure Term where
  i : Fin 17
  j : Fin 17
  alpha : ℕ
  rho : ℕ
  weight : ℤ

def slot (on : Bool) : Fin 17 → Fin 7 :=
  if on then ![0,0,6,0,1,0,2,3,2,0,0,4,0,0,5,6,0]
  else ![0,0,4,0,1,0,2,3,2,0,0,1,0,0,5,6,0]

def sign (on : Bool) (i : Fin 17) : ℤ := if on && i == 2 then -1 else 1

def exponent (on : Bool) (t : Term) := if on then 0 else t.rho

def coefficient (on : Bool) (t : Term) :=
  t.weight * sign on t.i * sign on t.j

def polynomial (on : Bool) (a r : ℂ) : List Term → Q
  | [] => 0
  | t :: ts =>
    C ((coefficient on t : ℂ) * a^t.alpha * r^exponent on t) *
      X (slot on t.i) * X (slot on t.j) + polynomial on a r ts

theorem quadratic (on : Bool) (a r : ℂ) (ts : List Term) :
    (polynomial on a r ts).IsHomogeneous 2 := by
  induction ts with
  | nil => exact isHomogeneous_zero _ ℂ _
  | cons t ts ih =>
    exact ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _) |>.mul
      (isHomogeneous_X ℂ _)).add ih

def unitCode (i : Fin 7) : ℕ := 64^(6-i.val)

def code (on : Bool) (t : Term) :=
  t.alpha + 64 * (exponent on t + 64 * (unitCode (slot on t.i) + unitCode (slot on t.j)))

def within (t : Term) : Bool := t.alpha < 64 && t.rho < 64

def omitBefore (on : Bool) (j : Fin 7) : List Term → Terms
  | [] => []
  | t :: ts =>
    if slot on t.i < j ∨ slot on t.j < j then omitBefore on j ts
    else (code on t,coefficient on t)::omitBefore on j ts

variable {B : Type} [CommRing B]

def point (a r : B) (x : Fin 7 → B) (n : ℕ) : B :=
  if n = 8 then a else if n = 7 then r else x (Fin.ofNat' 7 n)

theorem basis (a r : B) (x : Fin 7 → B) (i : Fin 7) :
    mon (point a r x) 7 (unitCode i) = x i := by
  fin_cases i <;> norm_num [mon,point,unitCode,Fin.ofNat']

theorem basis_small (i : Fin 7) : small 7 (unitCode i) = true := by
  fin_cases i <;> decide

theorem decode (a r : B) (x : Fin 7 → B) {u v : ℕ} (hu : u < 64) (hv : v < 64)
    (k : ℕ) : mon (point a r x) 9 (u + 64 * (v + 64 * k)) =
      a^u * (r^v * mon (point a r x) 7 k) := by
  have d (l m : ℕ) (h : l < 64) : (l+64*m)%64 = l ∧ (l+64*m)/64 = m := by omega
  rw [mon,(d _ _ hu).1,(d _ _ hu).2,mon,(d _ _ hv).1,(d _ _ hv).2]
  rfl

theorem decode_term (on : Bool) (a r : B) (x : Fin 7 → B) (t : Term)
    (h : within t = true) :
    mon (point a r x) 9 (code on t) =
      a^t.alpha * (r^exponent on t * (x (slot on t.i) * x (slot on t.j))) := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at h
  have v : exponent on t < 64 := by unfold exponent; split <;> simp [h]
  rw [code,decode _ _ _ h.1 v,mon_add _ _ _ _ (basis_small _) (basis_small _),basis,basis]

theorem image (on : Bool) (a r : ℂ) (j : Fin 7) (f : Q →+* B)
    (earlier : ∀ i, i < j → f (X i) = 0) (ts : List Term)
    (h : ts.all within = true) :
    value 9 (point (f (C a)) (f (C r)) (f ∘ X)) (omitBefore on j ts) =
      f (polynomial on a r ts) := by
  induction ts with
  | nil => simp [value,omitBefore,polynomial]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [omitBefore,polynomial,map_add,map_mul,map_mul]
    split
    · rename_i lt
      rcases lt with b|b <;> simp [earlier _ b,ih h.2]
    · rw [value,decode_term _ _ _ _ _ h.1,ih h.2]
      simp only [map_mul,map_pow,map_intCast,Function.comp_apply]
      ring

end
end Ericksen.AppendixJ.Minus
