import AppendixJ.JetRestore

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The last eighteen equations in HW = K compare the two orders
of differentiation. The first 81 are three copies of T. -/
def skew (W : Fin 3 → Fin 3 → Fin 6 → M) (i : Fin 3) (k : Fin 6) :=
  W (left i) (right i) k - W (right i) (left i) k

/-- The 45 linear combinations in the archived L block, with h = -r.
Each is proved below to vanish on the entire image of H. -/
def residual (r : ℂ) (B : Fin 3 → Fin 27 → M) (C : Fin 3 → Fin 6 → M)
    (i : Fin 45) : M :=
  let h := -r
  match i.val with
  | 0 => B 0 6 + (-1/h : ℂ) • B 0 2 + (-1/(h - 1) : ℂ) • B 0 4
  | 1 => B 0 10 + (-(h - 1)/(2*h) : ℂ) • B 0 2 + (-1/2 : ℂ) • B 0 4
  | 2 => B 0 13 + ((h - 1)/h : ℂ) • B 0 11 + (-2*(h - 1)/h : ℂ) • B 0 5
  | 3 => B 0 15 + (-2/h : ℂ) • B 0 5
  | 4 => B 0 18 + (-1/(2*(h - 1)) : ℂ) • B 0 4
  | 5 => B 0 19 + (-1 : ℂ) • B 0 9 + B 0 17 + (-1 : ℂ) • B 0 7
  | 6 => B 0 20 + (2*h/(h - 1) : ℂ) • B 0 16
  | 7 => B 0 21 + (-1/(2*h) : ℂ) • B 0 11
  | 8 => B 0 22 + (2*(h - 1)/h : ℂ) • B 0 8
  | 9 => B 0 23 + (-1 : ℂ) • B 0 17 + B 0 3 + B 0 7
  | 10 => B 0 24 + (2/h : ℂ) • B 0 8 + (2/(h - 1) : ℂ) • B 0 16
  | 11 => B 1 6 + (-1/h : ℂ) • B 1 2 + (-1/(h - 1) : ℂ) • B 1 4
  | 12 => B 1 10 + (-(h - 1)/(2*h) : ℂ) • B 1 2 + (-1/2 : ℂ) • B 1 4
  | 13 => B 1 13 + (-2*(h - 1)/h : ℂ) • B 1 5 + ((h - 1)/h : ℂ) • B 1 11
  | 14 => B 1 15 + (-2/h : ℂ) • B 1 5
  | 15 => B 1 18 + (-1/(2*(h - 1)) : ℂ) • B 1 4
  | 16 => B 1 19 + (-1 : ℂ) • B 1 7 + (-1 : ℂ) • B 1 9 + B 1 17
  | 17 => B 1 20 + (2*h/(h - 1) : ℂ) • B 1 16
  | 18 => B 1 21 + (-1/(2*h) : ℂ) • B 1 11
  | 19 => B 1 22 + (2*(h - 1)/h : ℂ) • B 1 8
  | 20 => B 1 23 + B 1 7 + (-1 : ℂ) • B 1 17 + B 1 3
  | 21 => B 1 24 + (2/(h - 1) : ℂ) • B 1 16 + (2/h : ℂ) • B 1 8
  | 22 => B 2 6 + (-1/h : ℂ) • B 2 2 + (-1/(h - 1) : ℂ) • B 2 4
  | 23 => B 2 10 + (-(h - 1)/(2*h) : ℂ) • B 2 2 + (-1/2 : ℂ) • B 2 4
  | 24 => B 2 13 + ((h - 1)/h : ℂ) • B 2 11 + (-2*(h - 1)/h : ℂ) • B 2 5
  | 25 => B 2 15 + (-2/h : ℂ) • B 2 5
  | 26 => B 2 18 + (-1/(2*(h - 1)) : ℂ) • B 2 4
  | 27 => B 2 19 + (-1 : ℂ) • B 2 9 + (-1 : ℂ) • B 2 7 + B 2 17
  | 28 => B 2 20 + (2*h/(h - 1) : ℂ) • B 2 16
  | 29 => B 2 21 + (-1/(2*h) : ℂ) • B 2 11
  | 30 => B 2 22 + (2*(h - 1)/h : ℂ) • B 2 8
  | 31 => B 2 23 + B 2 3 + B 2 7 + (-1 : ℂ) • B 2 17
  | 32 => B 2 24 + (2/(h - 1) : ℂ) • B 2 16 + (2/h : ℂ) • B 2 8
  | 33 => C 0 0 + (-1 : ℂ) • B 0 0 + B 0 8 + (-1 : ℂ) • B 1 1
  | 34 => C 0 4 + (-2/h : ℂ) • B 0 8 + (-2/h : ℂ) • B 1 5
  | 35 => C 1 0 + (-1 : ℂ) • B 0 7 + (-1 : ℂ) • B 0 9 + B 0 17 + (-1 : ℂ) • C 0 2 + (-1 : ℂ) • B 2 1 + ((h - 1)/(2*h) : ℂ) • B 1 2 + (1/2 : ℂ) • B 1 4
  | 36 => C 1 2 + (-(h - 1)/(2*h) : ℂ) • B 2 2 + B 0 16 + (-1/2 : ℂ) • B 2 4
  | 37 => C 1 3 + (-1 : ℂ) • B 0 16 + (-1 : ℂ) • B 0 12 + (-1 : ℂ) • B 2 14
  | 38 => C 1 4 + (2/h : ℂ) • B 0 3 + (2/h : ℂ) • B 0 7 + (2/h : ℂ) • B 1 14 + (-2/h : ℂ) • B 0 17 + (-2/h : ℂ) • C 0 3 + (-2/h : ℂ) • B 2 5
  | 39 => C 2 0 + (1/(2*(h - 1)) : ℂ) • B 0 4 + (-1 : ℂ) • B 1 9 + B 1 17 + C 0 1 + B 2 0 + (-1 : ℂ) • C 0 5 + (-1 : ℂ) • B 0 26 + (-1 : ℂ) • B 2 8
  | 40 => C 2 1 + (-1/(2*(h - 1)) : ℂ) • B 2 4 + (-1/(2*h) : ℂ) • B 1 11
  | 41 => C 2 2 + B 1 16 + (-1 : ℂ) • C 1 1 + (-1 : ℂ) • B 0 25 + C 1 5 + (-1 : ℂ) • B 2 7
  | 42 => C 2 3 + (-1 : ℂ) • B 1 12 + (1/(2*h) : ℂ) • B 0 11 + (-1 : ℂ) • B 1 16 + B 0 25 + (-1 : ℂ) • C 1 5 + B 2 7 + B 2 3
  | 43 => C 2 4 + (2/h : ℂ) • C 0 5 + (2/h : ℂ) • B 0 26 + (-2/h : ℂ) • B 1 17 + (2/h : ℂ) • B 2 8
  | 44 => C 2 5 + (-1 : ℂ) • B 2 26 + (-1 : ℂ) • B 1 25 + (-1/(2*h) : ℂ) • B 1 11
  | _ => 0

theorem map_residual (L : M →ₗ[ℂ] N) (r : ℂ) (B : Fin 3 → Fin 27 → M)
    (C : Fin 3 → Fin 6 → M) (i : Fin 45) :
    L (residual r B C i) = residual r (fun j => L ∘ B j) (fun j => L ∘ C j) i := by
  fin_cases i <;> simp [residual]

end
end Ericksen.AppendixJ.Jet
