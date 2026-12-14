import AppendixJ.PolarLayer

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {f : Poly n}
local notation "V" => Fin n → ℂ

def axis (i : Fin n) : V := fun j => if i = j then 1 else 0

def probe (i j : Fin n) := if i = j then axis i else axis i + axis j

/-- A first coefficient is linear even when there are arbitrarily
many terms of higher degree. -/
theorem linear_add (h : f ∈ vars n) (x y : V) :
    sample 1 (x+y) f = sample 1 x f + sample 1 y f := by
  refine peel (d:=0) (fun p => sample 1 (x+y) p = sample 1 x p + sample 1 y p)
    ?_ ?_ (by simp [sample]) (by simpa using h)
  · intro p q hp hq
    rw [sample_add,hp,hq,sample_add,sample_add]; ring
  · intro p _ i
    simp only [sample_X 0,degree_zero,Pi.add_apply,add_mul]

theorem linear_axes (h : f ∈ vars n) (x : V) :
    sample 1 x f = ∑ i, x i * sample 1 (axis i) f := by
  refine peel (d:=0) (fun p => sample 1 x p = ∑ i, x i * sample 1 (axis i) p)
    ?_ ?_ (by simp [sample]) (by simpa using h)
  · intro p q hp hq
    simp only [sample_add,mul_add,Finset.sum_add_distrib,hp,hq]
  · intro p _ i
    simp [sample_X 0,degree_zero,axis]

def cross (f : Poly n) (x y : V) :=
  sample 2 (x+y) f - sample 2 x f - sample 2 y f

theorem cross_add (f g : Poly n) (x y : V) :
    cross (f+g) x y = cross f x y + cross g x y := by
  simp only [cross,sample_add]; ring

theorem cross_symm (f : Poly n) (x y : V) : cross f x y = cross f y x := by
  unfold cross
  rw [add_comm x y]; ring

theorem cross_product (h : f ∈ vars n) (i : Fin n) (x y : V) :
    cross (f*X i) x y = x i * sample 1 y f + y i * sample 1 x f := by
  simp only [cross,sample_X 1,Pi.add_apply,linear_add h]; ring

theorem cross_diag (h : f ∈ vars n ^ 2) (x : V) :
    cross f x x = 2*sample 2 x f := by
  refine peel (d:=1) (fun p => cross p x x = 2*sample 2 x p) ?_ ?_ (by simp [cross,sample]) h
  · intro p q hp hq
    rw [cross_add,hp,hq,sample_add,mul_add]
  · intro p hp i
    rw [pow_one] at hp
    rw [cross_product hp,sample_X 1,two_mul]

theorem cross_left (h : f ∈ vars n ^ 2) (x y : V) :
    cross f x y = ∑ i, x i * cross f (axis i) y := by
  refine peel (d:=1) (fun p => cross p x y = ∑ i, x i * cross p (axis i) y)
    ?_ ?_ (by simp [cross,sample]) h
  · intro p q hp hq
    simp only [cross_add,hp,hq,mul_add,Finset.sum_add_distrib]
  · intro p hp i
    rw [pow_one] at hp
    simp only [cross_product hp,mul_add,Finset.sum_add_distrib]
    congr 1
    · simp [axis]
    · rw [linear_axes hp x,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Seven coordinate directions and their 21 distinct pairwise sums
test a quadratic on the entire seven-dimensional section. -/
theorem test_quadratic (h : f ∈ vars n ^ 2) :
    f ∈ vars n ^ 3 ↔ ∀ i j : Fin n, i ≤ j → sample 2 (probe i j) f = 0 := by
  rw [advance (d:=2) h]
  refine ⟨fun z i j _ => z _,fun tests => ?_⟩
  have ax (i : Fin n) : sample 2 (axis i) f = 0 := by simpa [probe] using tests i i le_rfl
  have off (i j : Fin n) (lt : i < j) : cross f (axis i) (axis j) = 0 := by
    rw [cross,ax,ax,sub_zero,sub_zero]
    simpa [probe,lt.ne] using tests i j lt.le
  have table (i j : Fin n) : cross f (axis i) (axis j) = 0 := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact off i j lt
    · rw [cross_diag h,ax,mul_zero]
    · rw [cross_symm,off _ _ gt]
  intro x
  have e (i : Fin n) : cross f (axis i) x = 0 := by
    rw [cross_symm,cross_left h]
    simp [table]
  have v := cross_diag h x
  rw [cross_left h] at v
  simpa [e,eq_comm] using v

theorem count : (Finset.univ.filter fun ij : Fin 7 × Fin 7 => ij.1 ≤ ij.2).card = 28 := by
  decide

end
end Ericksen.AppendixJ.Polar
