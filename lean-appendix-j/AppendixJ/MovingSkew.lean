import AppendixJ.MovingCenter
import AppendixJ.MinorRank

set_option maxHeartbeats 2000000
namespace Ericksen.AppendixJ
open Matrix

variable {K : Type*} [Field K]

/-- Skewness in a constant diagonal ruler. -/
def RulerSkew (d : Fin 3 → K) (G : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ i j, d i * G i j + d j * G j i = 0

/-- Cross product by a, followed on the right by the diagonal Gram matrix.
This realization requires no choice of a square root or unit vector. -/
def rotor (d a : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -d 1*a 2, d 2*a 1; d 0*a 2, 0, -d 2*a 0; -d 0*a 1, d 1*a 0, 0]

def rotorSquare (d a : Fin 3 → K) : K :=
  d 1*d 2*a 0^2 + d 2*d 0*a 1^2 + d 0*d 1*a 2^2

variable {d : Fin 3 → K} {G A : Matrix (Fin 3) (Fin 3) K}

theorem skew_rotor [CharZero K] (hd : ∀ i, d i ≠ 0) (h : RulerSkew d G) :
    ∃ a, G = rotor d a := by
  have diag (i) : G i i = 0 := by
    apply (mul_eq_zero.mp (show d i * G i i = 0 by linear_combination h i i/2)).resolve_left (hd i)
  refine ⟨![G 2 1/d 1,G 0 2/d 2,G 1 0/d 0],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotor,diag,hd] <;> field_simp [hd]
  · linear_combination h 0 1
  · linear_combination h 1 2
  · linear_combination h 2 0

theorem rotor_injective (hd : ∀ i, d i ≠ 0) : Function.Injective (rotor d) := by
  intro a b h
  have entry (i j) : rotor d a i j = rotor d b i j := congrFun (congrFun h i) j
  funext i
  fin_cases i
  · simpa [rotor,hd] using entry 2 1
  · simpa [rotor,hd] using entry 0 2
  · simpa [rotor,hd] using entry 1 0

theorem rotor_smul (d a : Fin 3 → K) (m : K) : rotor d (m • a) = m • rotor d a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotor] <;> ring

theorem rotor_commutator (d g a : Fin 3 → K) :
    rotor d g * rotor d (d*a) - rotor d (d*a) * rotor d g =
      rotor d (d * (rotor d g *ᵥ a)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotor,mul_apply,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem rotor_cubic (d g : Fin 3 → K) :
    rotor d g * (rotor d g * rotor d g) = (-rotorSquare d g) • rotor d g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotor,rotorSquare,mul_apply,Fin.sum_univ_three] <;> ring

theorem rotor_determinant (d g : Fin 3 → K) (z : K) :
    (rotor d g - z • (1 : Matrix (Fin 3) (Fin 3) K)).det = -z*(z^2+rotorSquare d g) := by
  simp [rotor,rotorSquare,det_fin_three,Matrix.one_apply]
  ring

end Ericksen.AppendixJ
