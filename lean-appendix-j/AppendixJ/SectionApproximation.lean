import AppendixJ.IndependentCut

namespace Ericksen.AppendixJ.Section
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1300000

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Filtration by total degree in the displacements, before solving for
the normal coordinates. -/
def vars (n : ℕ) : Ideal (Poly n) := Ideal.span (Set.range X)

variable {n m d : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B] {J : Ideal B}
    {x y : Fin n → B}

theorem centered_map (hx : ∀ i, x i ∈ J) : (vars n).map (aeval x) ≤ J := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change aeval (R := ℂ) x (X i) ∈ J
  rw [aeval_X]; exact hx i

theorem order_eval (hx : ∀ i, x i ∈ J) {p : Poly n} (h : p ∈ vars n ^ d) :
    aeval x p ∈ J ^ d := by
  have le : (vars n ^ d).map (aeval x) ≤ J ^ d := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (centered_map hx) _
  exact le (Ideal.mem_map_of_mem (aeval x) h)

theorem centered_eval (hx : ∀ i, x i ∈ J) {p : Poly n} (h : p ∈ vars n) :
    aeval x p ∈ J := centered_map hx (Ideal.mem_map_of_mem (aeval x) h)

/-- The missing linear term raises the order of agreement by one.
This argument is valid without reducedness or a choice of an analytic arc. -/
theorem quadratic_gain (hx : ∀ i, x i ∈ J) (hy : ∀ i, y i ∈ J)
    (close : ∀ i, x i - y i ∈ J ^ d) {p : Poly n} (h : p ∈ vars n ^ 2) :
    aeval x p - aeval y p ∈ J^(d+1) := by
  rw [pow_two] at h
  refine Submodule.smul_induction_on (I := vars n) (N := vars n)
    (p := fun q => aeval x q - aeval y q ∈ J^(d+1)) h ?_ ?_
  · intro f hf g hg
    change aeval x (f*g) - aeval y (f*g) ∈ _
    rw [map_mul,map_mul]
    have a := Ideal.mul_mem_mul (polynomial_readings_congr _ _ _ close f) (centered_eval hx hg)
    have b := Ideal.mul_mem_mul (polynomial_readings_congr _ _ _ close g) (centered_eval hy hf)
    rw [pow_succ]
    convert (J^d*J).add_mem a b using 1
    ring
  · intro f g hf hg
    rw [map_add,map_add,add_sub_add_comm]
    exact (J^(d+1)).add_mem hf hg

/-- Solved pivot equations on the whole cut. The term of order at
least two may contain all the higher terms of the original polynomial.
No local estimates occur in this data. -/
structure Reduction (K : Ideal (Poly n)) (free : Fin m → Fin n) where
  tangent : Fin n → Poly m
  nonlinear : Fin n → Poly n
  centered : ∀ i, tangent i ∈ vars m
  higher : ∀ i, nonlinear i ∈ vars n ^ 2
  pivot : ∀ i, X i - bind₁ (X ∘ free) (tangent i) - nonlinear i ∈ K

variable {K : Ideal (Poly n)} {free : Fin m → Fin n} (G : Reduction K free)

/-- Picard iteration in the degree filtration. The second approximation
includes the quadratic correction used in the cubic calculation. -/
def Reduction.graph (G : Reduction K free) : ℕ → Fin n → Poly m
  | 0 => fun _ => 0
  | k+1 => fun i => G.tangent i + bind₁ (G.graph k) (G.nonlinear i)

theorem Reduction.graph_eval (v : Fin m → B) (k : ℕ) (i : Fin n) :
    aeval v (G.graph (k+1) i) = aeval v (G.tangent i) +
      aeval (fun j => aeval v (G.graph k j)) (G.nonlinear i) := by
  rw [graph,map_add,aeval_bind₁]

theorem Reduction.graph_centered {v : Fin m → B} (hv : ∀ i, v i ∈ J) (k : ℕ) :
    ∀ i, aeval v (G.graph k i) ∈ J := by
  induction k with
  | zero => simp [graph]
  | succ k ih =>
    intro i
    rw [G.graph_eval]
    have le : J^2 ≤ J := by rw [pow_two]; exact Ideal.mul_le_left
    exact J.add_mem (centered_eval hv (G.centered i)) (le (order_eval ih (G.higher i)))

theorem Reduction.pivot_eq (kill : K ≤ RingHom.ker (aeval x)) (i : Fin n) :
    x i = aeval (x ∘ free) (G.tangent i) + aeval x (G.nonlinear i) := by
  have t := RingHom.mem_ker.mp (kill (G.pivot i))
  simp only [map_sub,aeval_X,aeval_bind₁,Function.comp_apply] at t
  change x i - _ - _ = 0 at t
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp t)

theorem Reduction.precision (hx : ∀ i, x i ∈ J) (kill : K ≤ RingHom.ker (aeval x))
    (k : ℕ) : ∀ i, x i - aeval (x ∘ free) (G.graph k i) ∈ J^(k+1) := by
  induction k with
  | zero => simpa [graph] using hx
  | succ k ih =>
    intro i
    have hy := G.graph_centered (v := x ∘ free) (fun j => hx _) k
    have gain := quadratic_gain hx hy ih (G.higher i)
    rw [G.graph_eval]
    rw [G.pivot_eq kill i]
    rw [add_sub_add_left_eq_sub]
    exact gain

end
end Ericksen.AppendixJ.Section
