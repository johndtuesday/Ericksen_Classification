import AppendixJ.MinusLinear

namespace Ericksen.AppendixJ.Minus
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 9000

def index : Fin 22 → Fin 214 :=
  ![3,5,26,32,37,41,43,47,49,56,79,105,156,171,178,179,181,182,187,188,198,213]

def numerator : Fin 22 → List Term :=
  ![q3,q5,q26,q32,q37,q41,q43,q47,q49,q56,q79,q105,q156,q171,q178,q179,q181,q182,q187,q188,q198,q213]

/-- Denominators of the restricted quadratics, before the choice of cuts. -/
def denominator (a r : ℂ) : Fin 22 → ℂ :=
  ![a^2*r,
    a^2*(a^2 + r),
    a*(a^2 + r),
    a*r,
    a,
    r^2,
    a^2*r*(a^2 + r),
    r^2*(a^2 + r),
    a*r^2,
    a^2*r^2*(a^2 + r),
    a*r,
    a,
    a*r,
    a,
    a^2*r*(a^2 + 1)*(a^2 + r),
    a*r^2*(a^2 + 1)*(a^2 + r),
    r^2,
    r^2,
    a^2*r*(a^2 + r),
    a*(a^2 + r),
    r^2*(a^2 + r),
    r]

theorem table_index : table = List.ofFn numerator := by rfl

theorem allowed (j : Fin 22) : ¬ pivot (index j) ∧ index j ≠ 52 := by
  revert j
  unfold pivot
  decide +kernel

theorem denominator_ne {a r : ℂ} (u : Units a r) (j : Fin 22) :
    denominator a r j ≠ 0 := by
  have := u.angle
  have := u.scale
  have := u.first
  have := u.second
  fin_cases j <;> simp only [denominator,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_one] <;> repeat' first | assumption | apply pow_ne_zero | apply mul_ne_zero

/-- The specialized corrections have no division by a lost pivot. -/
def restricted {M : Type} [AddCommGroup M] [Module ℂ M]
    (a : ℂ) (f : Fin 214 → M) (i : Fin 214) : M :=
  if i = 56 then f i - a^2 • f 44
  else if i = 79 then f i + (6:ℂ) • f 0 - (6:ℂ) • f 7 - f 52
  else if i = 178 then f i - (2:ℂ) • f 40
  else if i = 179 then f i + (2*a) • f 40
  else if i = 213 then f i - a^2 • f 192
  else f i

def factor (a p : ℂ) (i : Fin 214) :=
  if i = 56 then 8*p
  else if i = 79 then 8*(p+1)
  else if i = 178 then 8*(p+1)
  else if i = 179 then 8*a*p*(p+1)
  else if i = 213 then p
  else 1

theorem specialize {a p : ℂ} (e : p*a^2 = 1) (f : Fin 214 → ℂ) (i : Fin 214) :
    adjust a p f i = factor a p i * restricted a f i := by
  simp only [adjust,e,factor,restricted,smul_eq_mul]
  split_ifs
  · linear_combination 8*f 44*e
  · ring
  · ring
  · linear_combination -16*(p+1)*f 40*e
  · linear_combination f 192*e
  · ring

theorem factor_ne {a p : ℂ} (ha : a ≠ 0) (hp : p ≠ 0) (hn : p+1 ≠ 0)
    (i : Fin 214) : factor a p i ≠ 0 := by
  unfold factor
  split_ifs <;> simp [ha,hp,hn]

end
end Ericksen.AppendixJ.Minus
