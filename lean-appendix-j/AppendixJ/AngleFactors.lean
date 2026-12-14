import AppendixJ.FixedSpectrum

namespace Ericksen.AppendixJ.Angle
open Polynomial
noncomputable section
set_option maxHeartbeats 1600000

/-- A shape records the degree *after* specializing the two stretches. -/
structure Shape (p : ℂ[X]) (n : ℕ) (c : ℂ) : Prop where
  nz : p ≠ 0
  degree : p.natDegree = n
  lead : p.leadingCoeff = c

def step (p : ℂ[X]) (a : ℂ) := p * X + C a

theorem start {c : ℂ} (h : c ≠ 0) : Shape (C c) 0 c :=
  ⟨C_ne_zero.mpr h, natDegree_C _, leadingCoeff_C _⟩

theorem Shape.next {p : ℂ[X]} {n : ℕ} {c : ℂ} (h : Shape p n c) (a : ℂ) :
    Shape (step p a) (n+1) c := by
  have deg : (step p a).natDegree = n+1 := by
    rw [step, natDegree_add_C, natDegree_mul_X h.nz, h.degree]
  have lt : (C a).natDegree < (p * X).natDegree := by
    rw [natDegree_C,natDegree_mul_X h.nz]; exact Nat.succ_pos _
  exact ⟨ne_zero_of_natDegree_gt (show 0 < (step p a).natDegree by rw [deg]; exact Nat.succ_pos _),deg,
    (leadingCoeff_add_of_degree_lt' (degree_lt_degree lt)).trans
      (leadingCoeff_mul_X.trans h.lead)⟩

theorem Shape.mul {p q : ℂ[X]} {n m : ℕ} {c d : ℂ} (h : Shape p n c)
    (k : Shape q m d) : Shape (p*q) (n+m) (c*d) :=
  ⟨mul_ne_zero h.nz k.nz, by rw [natDegree_mul h.nz k.nz,h.degree,k.degree],
    by rw [leadingCoeff_mul,h.lead,k.lead]⟩

variable (s u : ℂ)

def H := (s-u)*(u-1)
def gp := step (C (s*(u-1))) (s-u)
def gm := step (C (s*(u-1))) (-(s-u))
def tilt := step (C (s-u)) (u-1)
def cross := step (C (s-u)) (-(u-1))
def D := step (step (C (s*H s u)) (-(s-1)*(s-u^2)/3)) (-H s u)
def J := step (step (C (s*H s u))
  (-(s^2*u+3*s^2+3*s*u^2-14*s*u+3*s+3*u^2+u)/3)) (H s u)
def alt := step (step (C (s*(s-u))) (s^2+3*s*u-3*s-u)) (-3*(s-u))

def E3 := step (step (step (C (s^2*(u-1))) (-s*(s*u+4*s-4*u-1)/3))
  (-(s^2+4*s*u-4*s-u)/3)) (s-u)
def E4 := step (step (step (step (C (s^2*H s u))
  (-s*(s-1)*(s*u+4*s-4*u^2-u)/4))
  (-(s^3+s^2*u^2+8*s^2*u-10*s^2-10*s*u^2+8*s*u+s+u^2)/4))
  (-(s-1)*(s*u-4*s+4*u^2-u)/4)) (H s u)

/-- The quartic in the denominator of k, normalized as in forms.json. -/
def L := step (step (step (step (C (s^2*H s u))
  (-s*(s-1)*(2*s*u+9*s-9*u^2-2*u)/9))
  (-2*(s^3+s^2*u^2+9*s^2*u-11*s^2-11*s*u^2+9*s*u+s+u^2)/9))
  (-(s-1)*(2*s*u-9*s+9*u^2-2*u)/9)) (H s u)

def common := gp s u * gm s u * cross s u * D s u * J s u * L s u
def reduced := common s u * E4 s u
def exceptional := reduced s u * E3 s u
def independent := common s u * alt s u

structure Simple (s u : ℂ) : Prop where
  s0 : s ≠ 0
  u0 : u ≠ 0
  s1 : s ≠ 1
  u1 : u ≠ 1
  su : s ≠ u

theorem of_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (x1 : x ≠ 1)
    (y1 : y ≠ 1) (xy : x ≠ y) : Simple x y :=
  ⟨by exact_mod_cast hx.ne', by exact_mod_cast hy.ne', by exact_mod_cast x1,
    by exact_mod_cast y1, by exact_mod_cast xy⟩

variable {s u} (h : Simple s u)
include h

theorem Simple.hne : H s u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h.su) (sub_ne_zero.mpr h.u1)
theorem Simple.pne : s*(u-1) ≠ 0 := mul_ne_zero h.s0 (sub_ne_zero.mpr h.u1)
theorem Simple.sH : s*H s u ≠ 0 := mul_ne_zero h.s0 h.hne
theorem Simple.sqH : s^2*H s u ≠ 0 := mul_ne_zero (pow_ne_zero _ h.s0) h.hne

/-- Table of leading coefficients. The signs in the two linear pivots
affect their constant terms only. -/
theorem Simple.shapes :
    Shape (gp s u) 1 (s*(u-1)) ∧ Shape (gm s u) 1 (s*(u-1)) ∧
    Shape (cross s u) 1 (s-u) ∧ Shape (D s u) 2 (s*H s u) ∧
    Shape (J s u) 2 (s*H s u) ∧ Shape (L s u) 4 (s^2*H s u) ∧
    Shape (E3 s u) 3 (s^2*(u-1)) ∧ Shape (E4 s u) 4 (s^2*H s u) := by
  have c := start h.pne
  have q := start h.sH
  have p := start h.sqH
  exact ⟨c.next _, c.next _, (start (sub_ne_zero.mpr h.su)).next _,
    (q.next _).next _, (q.next _).next _, (((p.next _).next _).next _).next _,
    (((start (mul_ne_zero (pow_ne_zero 2 h.s0) (sub_ne_zero.mpr h.u1))).next _).next _).next _,
    (((p.next _).next _).next _).next _⟩

theorem Simple.auxiliary :
    Shape (tilt s u) 1 (s-u) ∧ Shape (alt s u) 2 (s*(s-u)) := by
  have q := sub_ne_zero.mpr h.su
  exact ⟨(start q).next _, ((start (mul_ne_zero h.s0 q)).next _).next _⟩

theorem Simple.degrees :
    (common s u).natDegree = 11 ∧ (independent s u).natDegree = 13 ∧
    (reduced s u).natDegree = 15 ∧ (exceptional s u).natDegree = 18 := by
  obtain ⟨p,m,q,d,j,l,e,f⟩ := h.shapes
  have c := ((((p.mul m).mul q).mul d).mul j).mul l
  exact ⟨c.degree, (c.mul h.auxiliary.2).degree, (c.mul f).degree, ((c.mul f).mul e).degree⟩

theorem Simple.angle_counts :
    (exceptionalAngles (exceptional s u)).card ≤ 38 ∧
      (exceptionalAngles (reduced s u)).card ≤ 32 :=
  exceptional_counts h.degrees.2.2.2.le h.degrees.2.2.1.le

theorem Simple.independent_ne : independent s u ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < (independent s u).natDegree by rw [h.degrees.2.1]; decide)

theorem Simple.exceptional_ne : exceptional s u ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < (exceptional s u).natDegree by rw [h.degrees.2.2.2]; decide)

theorem Simple.reduced_ne : reduced s u ≠ 0 :=
  ne_zero_of_natDegree_gt (show 0 < (reduced s u).natDegree by rw [h.degrees.2.2.1]; decide)

end
end Ericksen.AppendixJ.Angle
