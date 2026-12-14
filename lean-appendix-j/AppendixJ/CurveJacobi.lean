import AppendixJ.CurveCurvature

set_option maxHeartbeats 800000
namespace Ericksen.AppendixJ
variable {K : Type*} [Field K] [Algebra ℂ K] (F : CurveFrame K)

def jacobiPart (i j s k : Fin 3) : K :=
  F.D i (F.b j s k) + F.h i * F.b j s k + ∑ n, F.b j s n * F.b i n k

def jacobiCycle (i j s k : Fin 3) : K :=
  jacobiPart F i j s k + jacobiPart F j s i k + jacobiPart F s i j k

theorem jacobi_part_reverse (i j s k : Fin 3) :
    jacobiPart F i j s k = -jacobiPart F i s j k := by
  have h : F.b j s = -F.b s j := funext (F.skew j s)
  simp only [jacobiPart,h,Pi.neg_apply,map_neg,mul_neg,neg_mul,Finset.sum_neg_distrib]
  ring

theorem jacobi_cycle_rotate (i j s k : Fin 3) :
    jacobiCycle F i j s k = jacobiCycle F j s i k := by
  unfold jacobiCycle
  ring

theorem jacobi_cycle_reverse (i j s k : Fin 3) :
    jacobiCycle F i j s k = -jacobiCycle F i s j k := by
  unfold jacobiCycle
  rw [jacobi_part_reverse F i j s,jacobi_part_reverse F j s i,jacobi_part_reverse F s i j]
  ring

variable {F} [CharZero K]

/-- The three output rows at the single alternating triple suffice. -/
theorem frame_jacobi_of_triple (h : ∀ k, jacobiCycle F 0 1 2 k = 0) : FrameJacobi F := by
  intro i j s k
  have rep (a b) : jacobiCycle F a b b k = 0 := by
    linear_combination jacobi_cycle_reverse F a b b k / 2
  have first (a b) : jacobiCycle F a a b k = 0 := by
    rw [jacobi_cycle_rotate F,jacobi_cycle_rotate F a b a,rep]
  have last (a b) : jacobiCycle F a b a k = 0 := by rw [jacobi_cycle_rotate F,rep]
  have r : jacobiCycle F 0 2 1 k = 0 := by rw [jacobi_cycle_reverse F,h,neg_zero]
  have all : jacobiCycle F i j s k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases s
    · exact rep 0 0
    · exact first 0 1
    · exact first 0 2
    · exact last 0 1
    · exact rep 0 1
    · exact h k
    · exact last 0 2
    · exact r
    · exact rep 0 2
    · exact rep 1 0
    · exact last 1 0
    · exact (jacobi_cycle_rotate F 1 0 2 k).trans (r)
    · exact first 1 0
    · exact rep 1 1
    · exact first 1 2
    · exact (jacobi_cycle_rotate F 0 1 2 k).symm.trans (h k)
    · exact last 1 2
    · exact rep 1 2
    · exact rep 2 0
    · exact (jacobi_cycle_rotate F 2 0 1 k).trans (h k)
    · exact last 2 0
    · exact (jacobi_cycle_rotate F 0 2 1 k).symm.trans (r)
    · exact rep 2 1
    · exact last 2 1
    · exact first 2 0
    · exact first 2 1
    · exact rep 2 2
  rw [jacobiCycle,jacobi_part_reverse F j s i] at all
  simp only [jacobiPart] at all
  have mirror : (∑ n, F.b i j n * F.b n s k) = -(∑ n, F.b i j n * F.b s n k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ => by rw [F.skew n s k,mul_neg])
  simp only [Finset.sum_sub_distrib,mirror]
  linear_combination all

end Ericksen.AppendixJ
