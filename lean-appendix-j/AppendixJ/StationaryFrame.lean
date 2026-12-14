import AppendixJ.StationaryDerivations

set_option maxHeartbeats 1100000

namespace Ericksen.AppendixJ

/-- Coefficients of C(X,Y) = B(X,Y) - k(X)Y + k(Y)X in the rescaled frame. -/
def stationaryCoeff (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) (i j n : Fin 3) : ℂ :=
  constantCoeff x i j n - (if n = j then k i else 0) + (if n = i then k j else 0)

theorem stationary_skew (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) (i j n : Fin 3) :
    stationaryCoeff x k i j n = -stationaryCoeff x k j i n := by
  have skew : constantCoeff x i j n = -constantCoeff x j i n := by
    fin_cases i <;> fin_cases j <;> simp [constantCoeff]
  unfold stationaryCoeff
  rw [skew]
  ring

theorem stationary_kernel_ideal (x : Fin 17 → ℂ) (k : Fin 3 → ℂ)
    (ann : ∀ i j, ∑ n, constantCoeff x i j n * k n = 0) (i j : Fin 3) :
    ∑ n, stationaryCoeff x k i j n * k n = 0 := by
  simp [stationaryCoeff,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ite_mul,ann,mul_comm (k j) (k i)]

/-- Each bracket entry has weight one. -/
theorem stationary_coeff_rate (x : Fin 17 → ℂ) (r : ℂ) (i j n : Fin 3) :
    constantCoeff (r • jetEuler x) i j n = r * constantCoeff x i j n := by
  have wt (m : Fin 17) (lo : m.val < 9) : (r • jetEuler x) m = r*x m := by
    have eq : cylinderWeight m = 1 := by fin_cases m <;> first | rfl | simp at lo
    simp [jetEuler,eq]
  fin_cases i <;> fin_cases j <;> fin_cases n <;>
    simp [constantCoeff,wt 0 (by decide),wt 1 (by decide),wt 2 (by decide),
      wt 3 (by decide),wt 4 (by decide),wt 5 (by decide),wt 6 (by decide),
      wt 7 (by decide),wt 8 (by decide)]

theorem stationary_pressure_rate (x : Fin 17 → ℂ) (r : ℂ) (a : Fin 2) (j : Fin 3) :
    constantForce (r • jetEuler x) a j = r * constantForce x a j := by
  have wt (m : Fin 17) (lo : m.val < 9) : (r • jetEuler x) m = r*x m := by
    have eq : cylinderWeight m = 1 := by fin_cases m <;> first | rfl | simp at lo
    simp [jetEuler,eq]
  fin_cases a <;> fin_cases j <;>
    simp [constantForce,wt 0 (by decide),wt 1 (by decide),wt 3 (by decide),
      wt 5 (by decide),wt 7 (by decide),wt 8 (by decide)] <;> ring

/-- Jacobi for C follows from the differential Jacobi rows and k(B)=0.
Only the triple 012 is required since the coefficients are alternating. -/
theorem stationary_jacobi {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (rows : SpatialCoframe s u x F) (k : Fin 3 → ℂ) (col : ∀ j, F.col j = k j • jetEuler x)
    (ann : ∀ i j, ∑ n, constantCoeff x i j n * k n = 0) (l : Fin 3) :
    let c := stationaryCoeff x k
    ∑ n, (c 1 2 n*c 0 n l+c 2 0 n*c 1 n l+c 0 1 n*c 2 n l) = 0 := by
  have j := rows.jacobi l
  simp only [col,stationary_coeff_rate] at j
  have a := ann 1 2
  have b := ann 2 0
  have d := ann 0 1
  simp [Fin.sum_univ_three,constantCoeff] at a b d
  fin_cases l <;> simp [Fin.sum_univ_three,stationaryCoeff,constantJacobi,constantCoeff] at j ⊢
  · linear_combination j+a
  · linear_combination j+b
  · linear_combination j+d

/-- The two independent principal forces, and hence their linear
combinations, are characters of the constant bracket C. -/
theorem stationary_force_character {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (rows : SpatialCoframe s u x F) (k : Fin 3 → ℂ) (col : ∀ j, F.col j = k j • jetEuler x)
    (a : Fin 2) (i j : Fin 3) :
    ∑ n, stationaryCoeff x k i j n * constantForce x a n = 0 := by
  have main (p q : Fin 3) (lt : p < q) :
      ∑ n, stationaryCoeff x k p q n * constantForce x a n = 0 := by
    have h := rows.curl a p q lt
    simp only [col,stationary_pressure_rate,constantCurl] at h
    simp [stationaryCoeff,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul]
    linear_combination -h
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact main i j lt
  · apply Finset.sum_eq_zero
    intro n _
    have z : stationaryCoeff x k i i n = 0 := by
      linear_combination (stationary_skew x k i i n)/2
    rw [z,zero_mul]
  · simp only [stationary_skew x k i j,neg_mul,Finset.sum_neg_distrib,main j i gt,neg_zero]

end Ericksen.AppendixJ
