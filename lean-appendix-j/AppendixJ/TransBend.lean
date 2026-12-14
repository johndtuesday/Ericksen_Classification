import AppendixJ.NormalHigher

namespace Ericksen.AppendixJ.Transverse
open Pivot Normal
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

variable {s u a : ℂ}

/-- Two coordinates suffice for forcing supported in rows 40 and 44.
Here r = p a², k = p a, and U and V are the normalized right sides. -/
def bend5 (r U V : ℂ) := (U + (r+3)*V)/(4*(r+1))

def bend8 (r k U V : ℂ) := ((3*r+1)*V-U)/(4*(r+1)*k)

theorem block {r k : ℂ} (hr : r+1 ≠ 0) (hk : k ≠ 0) (U V : ℂ) :
    (3*r+1)*bend5 r U V - k*(r+3)*bend8 r k U V = U ∧
    k*bend8 r k U V + bend5 r U V = V := by
  unfold bend5 bend8
  constructor <;> field_simp <;> ring

def pairOfRows (s u a f g : ℂ) : Fin 7 → ℂ :=
  let m := gap s u
  let p := ratio s u
  let r := p*a^2
  let U := p*f/2
  let V := p*g/(2*u*Pivot.scale s u*m*(r-1))
  ![0,bend5 r U V,bend8 r (p*a) U V,0,0,0,0]

theorem block_solution (c : Chart s u a) (f g : ℂ) :
    jac s u a (pairOfRows s u a f g) = ![0,0,0,-(ratio s u*f),-(ratio s u*g),0,0] := by
  have h := block c.plus (mul_ne_zero c.p c.nz) (ratio s u*f/2)
    (ratio s u*g/(2*u*Pivot.scale s u*gap s u*(ratio s u*a^2-1)))
  have h2 := congrArg (fun x => (2*u*Pivot.scale s u*gap s u*(ratio s u*a^2-1))*x) h.2
  dsimp only at h2
  rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) c.spec.u0) c.h) c.m) c.minus)] at h2
  funext i
  fin_cases i <;> simp [jac,system,profile,insertSolved,pairOfRows,Pivot.first,delta]
  · linear_combination -2*h.1
  · linear_combination h2

/-- The inverse chosen in the construction of the graph agrees with the
two-coordinate solution, independently of any formula for its other columns. -/
theorem two_columns (c : Chart s u a) (f g : ℂ) :
    -(ratio s u*f) • inverse c 3 + -(ratio s u*g) • inverse c 4 =
      pairOfRows s u a f g := by
  apply nonsingular c
  rw [map_add,map_smul,map_smul,is_inverse c,is_inverse c,block_solution c]
  funext i
  fin_cases i <;> simp [Pi.single_apply]

end
end Ericksen.AppendixJ.Transverse
