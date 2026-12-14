import AppendixJ.CurveExclusion
import AppendixJ.ScaleConnection

namespace Ericksen.AppendixJ
variable {K : Type*} [Field K] {O : Subring K} {a b : Fin 3 → K} {i j k : Fin 3}

def flagVector (O : Subring K) (v : Fin 3 → K) : Prop := ∀ n, v n ∈ O

/-- Solve both rows, prescribing the omitted coordinate. The permitted
right-hand sides are arbitrary regular triples. -/
theorem pivot_coordinates (P : CurvePivot O a b i j k) {u w t : K}
    (ru : u ∈ O) (rw' : w ∈ O) (rt : t ∈ O) :
    ∃ z : Fin 3 → K, flagVector O z ∧ z ⬝ᵥ a = u ∧ z ⬝ᵥ b = w ∧ z k = t := by
  let d := a i*b j-a j*b i
  let A := u-t*a k
  let B := w-t*b k
  let x := d⁻¹*(A*b j-B*a j)
  let y := d⁻¹*(B*a i-A*b i)
  have ra := O.sub_mem ru (O.mul_mem rt (P.row₁ k))
  have rb := O.sub_mem rw' (O.mul_mem rt (P.row₂ k))
  have rx : x ∈ O := O.mul_mem P.unit (O.sub_mem (O.mul_mem ra (P.row₂ j)) (O.mul_mem rb (P.row₁ j)))
  have ry : y ∈ O := O.mul_mem P.unit (O.sub_mem (O.mul_mem rb (P.row₁ i)) (O.mul_mem ra (P.row₂ i)))
  let c : Fin 3 → Fin 3 := ![i,j,k]
  let r : Fin 3 → K := ![x,y,t]
  have reg (l) : r l ∈ O := by fin_cases l <;> first | exact rx | exact ry | exact rt
  have nd : d ≠ 0 := P.nz
  refine ⟨insertSlots c r,insert_regular c r reg,?_,?_,?_⟩
  · rw [insert_dot,dotProduct,Fin.sum_univ_three]
    change x*a i + y*a j + t*a k = u
    dsimp [x,y]
    field_simp [nd]
    dsimp [A,B,d]
    ring
  · rw [insert_dot,dotProduct,Fin.sum_univ_three]
    change x*b i + y*b j + t*b k = w
    dsimp [x,y]
    field_simp [nd]
    dsimp [A,B,d]
    ring
  · obtain ⟨_,ik,jk⟩ := P.distinct
    simp [insertSlots,c,r,Fin.sum_univ_three,Pi.single_apply,Ne.symm ik,Ne.symm jk]

theorem pivot_coordinates_unique (P : CurvePivot O a b i j k)
    (z y : Fin 3 → K) (h : z ⬝ᵥ a = y ⬝ᵥ a) (g : z ⬝ᵥ b = y ⬝ᵥ b)
    (e : z k = y k) : z = y := by
  apply sub_eq_zero.mp
  exact pivot_kernel_coordinate P (by rw [sub_dotProduct,h,sub_self])
    (by rw [sub_dotProduct,g,sub_self]) (by rw [Pi.sub_apply,e,sub_self])

/-- Ordered basis adapted to K ⊂ P ⊂ O³. The first row is the
projected motion, the second the scale motion, and k completes the flag. -/
structure LocalFlag (O : Subring K) (a b : Fin 3 → K) (k : Fin 3) where
  q : Fin 3 → K
  p : Fin 3 → K
  v : Fin 3 → K
  horizontal : flagVector O q ∧ q ⬝ᵥ a = 1 ∧ q ⬝ᵥ b = 0 ∧ q k = 0
  proper : flagVector O p ∧ p ⬝ᵥ a = 0 ∧ p ⬝ᵥ b = 1 ∧ p k = 0
  killing : flagVector O v ∧ v ⬝ᵥ a = 0 ∧ v ⬝ᵥ b = 0 ∧ v k = 1

theorem pivot_local_flag (P : CurvePivot O a b i j k) : Nonempty (LocalFlag O a b k) := by
  obtain ⟨q,hq⟩ := pivot_coordinates P O.one_mem O.zero_mem O.zero_mem
  obtain ⟨p,hp⟩ := pivot_coordinates P O.zero_mem O.one_mem O.zero_mem
  obtain ⟨v,hv⟩ := pivot_coordinates P O.zero_mem O.zero_mem O.one_mem
  exact ⟨⟨q,p,v,hq,hp,hv⟩⟩

theorem flag_decomposition (P : CurvePivot O a b i j k) (L : LocalFlag O a b k)
    (z : Fin 3 → K) :
    z = (z ⬝ᵥ a) • L.q + (z ⬝ᵥ b) • L.p + z k • L.v := by
  obtain ⟨_,qa,qb,qk⟩ := L.horizontal
  obtain ⟨_,pa,pb,pk⟩ := L.proper
  obtain ⟨_,va,vb,vk⟩ := L.killing
  apply pivot_coordinates_unique P <;>
    simp [add_dotProduct,smul_dotProduct,qa,qb,qk,pa,pb,pk,va,vb,vk]

end Ericksen.AppendixJ
