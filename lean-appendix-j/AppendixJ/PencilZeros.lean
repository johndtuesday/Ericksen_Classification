import AppendixJ.TiltAssembly

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

variable {q : Fin 214 → Poly 7} {s u : ℂ}

theorem zeros_on_plane (h : Table s u a q) (x t : ℂ)
    (e : eval (collisionPlane a x t) (pencil s u a) = 0) :
    ∀ g ∈ listQ q, eval (collisionPlane a x t) g = 0 := by
  let I := RingHom.ker (eval (collisionPlane a x t))
  have cut : Ideal.span {X 5} ≤ I :=
    (Ideal.span_singleton_le_iff_mem _).mpr (by simp [I,collisionPlane])
  have two : stageTwo ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl|rfl|rfl) <;> simp [I,RingHom.mem_ker,W,collisionPlane]
  have a0 := RingHom.mem_ker.mp (two h.at51)
  have a1 := RingHom.mem_ker.mp (Pivot.on_plane a x t h.at55)
  have a2 := RingHom.mem_ker.mp (Pivot.on_plane a x t h.at178)
  rintro g (hg | ⟨i,rfl⟩)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · simp [h.at156,collisionPlane]
    · simpa [L,collisionPlane] using a0
    · rw [map_sub,sub_eq_zero] at a1
      rw [a1,row55,map_add,map_mul,e,mul_zero]
      simp [collisionPlane]
    · rw [map_sub,sub_eq_zero] at a2
      rw [a2,row178,map_add,map_mul,e,mul_zero]
      simp [collisionPlane]
  · have r := RingHom.mem_ker.mp (cut (h.middle i))
    rw [map_sub,sub_eq_zero] at r
    rw [Function.comp_apply,r]
    fin_cases i <;> simp [middle,block,W,collisionPlane]

/-- Keep the conic unnormalized. This identifies the exact zero set
even when the coefficient of the first square vanishes. -/
theorem zeros_iff (c : Chart s u a) (h : Table s u a q) (y : F) :
    (∀ g ∈ listQ q, eval y g = 0) ↔
    y = collisionPlane a (y 0) (y 6) ∧ eval y (pencil s u a) = 0 := by
  constructor
  · intro z
    have eq := independent_plane ⟨_,powers c h⟩ y z
    have b := RingHom.mem_ker.mp (Pivot.on_plane a (y 0) (y 6) h.at55)
    rw [← eq,map_sub,sub_eq_zero,z _ (Or.inl (by simp)),row55,map_add,map_mul,eval_C] at b
    have y3 : y 3 = 0 := congrFun eq 3
    simp [y3,lead_ne c] at b
    exact ⟨eq,by simpa [eq_comm] using b⟩
  · rintro ⟨eq,e⟩
    have v : eval (collisionPlane a (y 0) (y 6)) (pencil s u a) = 0 := by rw [← eq,e]
    rw [eq]
    exact zeros_on_plane h (y 0) (y 6) v

end
end Ericksen.AppendixJ.Pencil
