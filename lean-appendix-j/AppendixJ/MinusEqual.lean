import AppendixJ.MinusListed
import AppendixJ.MinusOn9
import AppendixJ.MinusOn4
import AppendixJ.MinusOn8
import AppendixJ.MinusOn7
import AppendixJ.MinusOn11
import AppendixJ.MinusOn14
import AppendixJ.MinusOn15

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ


theorem progression9Factor (a : ℂ) :
    scalar a 1 progression9Scalar = -(9216*a^3*(a^2 + 1)^2) := by
  norm_num [progression9Scalar,scalar]
  ring

theorem progression9Used : ∀ t ∈ progression9Factors, t.2 ∈ table := by
  intro t h
  simp only [progression9Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact listed5
  exact listed26
  exact listed37
  exact listed41
  exact listed43
  exact listed47
  exact listed49
  exact listed105
  exact listed156
  exact listed171
  exact listed178
  exact listed179
  exact listed181
  exact listed182
  exact listed187

theorem progression9Power {a : ℂ} (u : Units a 1) :
    X 0 ^ 2 ∈ stage true a 1 0 := by
  refine member progression9Check (by decide) (by decide +kernel) ?_ progression9Used
  rw [progression9Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem progression4Factor (a : ℂ) :
    scalar a 1 progression4Scalar = -(64*a^5*(a^2 + 1)) := by
  norm_num [progression4Scalar,scalar]
  ring

theorem progression4Used : ∀ t ∈ progression4Factors, t.2 ∈ table := by
  intro t h
  simp only [progression4Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  exact listed41
  exact listed181
  exact listed182
  exact listed213

theorem progression4Power {a : ℂ} (u : Units a 1) :
    X 1 ^ 2 ∈ stage true a 1 1 := by
  refine member progression4Check (by decide) (by decide +kernel) ?_ progression4Used
  rw [progression4Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem progression8Factor (a : ℂ) :
    scalar a 1 progression8Scalar = -(16*(a^2 + 1)) := by
  norm_num [progression8Scalar,scalar]
  ring

theorem progression8Used : ∀ t ∈ progression8Factors, t.2 ∈ table := by
  intro t h
  simp only [progression8Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  exact listed213

theorem progression8Power {a : ℂ} (u : Units a 1) :
    X 2 ^ 2 ∈ stage true a 1 2 := by
  refine member progression8Check (by decide) (by decide +kernel) ?_ progression8Used
  rw [progression8Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem progression7Factor (a : ℂ) :
    scalar a 1 progression7Scalar = -(46080*a^6*(a^2 + 1)^2) := by
  norm_num [progression7Scalar,scalar]
  ring

theorem progression7Used : ∀ t ∈ progression7Factors, t.2 ∈ table := by
  intro t h
  simp only [progression7Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact listed5
  exact listed5
  exact listed5
  exact listed5
  exact listed5
  exact listed49
  exact listed56
  exact listed56
  exact listed56
  exact listed156
  exact listed156
  exact listed156
  exact listed156
  exact listed156
  exact listed156
  exact listed156
  exact listed178
  exact listed178
  exact listed178
  exact listed181
  exact listed198

theorem progression7Power {a : ℂ} (u : Units a 1) :
    X 3 ^ 4 ∈ stage true a 1 3 := by
  refine member progression7Check (by decide) (by decide +kernel) ?_ progression7Used
  rw [progression7Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem progression11Factor (a : ℂ) :
    scalar a 1 progression11Scalar = -(8*a^2) := by
  norm_num [progression11Scalar,scalar]

theorem progression11Used : ∀ t ∈ progression11Factors, t.2 ∈ table := by
  intro t h
  simp only [progression11Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  exact listed181

theorem progression11Power {a : ℂ} (u : Units a 1) :
    X 4 ^ 2 ∈ stage true a 1 4 := by
  refine member progression11Check (by decide) (by decide +kernel) ?_ progression11Used
  rw [progression11Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem progression14Factor (a : ℂ) :
    scalar a 1 progression14Scalar = -(8*a^2*(a^2 - 11)*(a^2 + 1)) := by
  norm_num [progression14Scalar,scalar]
  ring

theorem progression14Used : ∀ t ∈ progression14Factors, t.2 ∈ table := by
  intro t h
  simp only [progression14Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  exact listed3
  exact listed56
  exact listed178

theorem progression14Power {a : ℂ} (u : Units a 1) (good : a^2 ≠ 11) :
    X 5 ^ 2 ∈ stage true a 1 5 := by
  refine member progression14Check (by decide) (by decide +kernel) ?_ progression14Used
  rw [progression14Factor,neg_ne_zero]
  have h : a^2-11 ≠ 0 := sub_ne_zero.mpr good
  simp [mul_eq_zero,u.angle,u.first,h]

theorem progression15Factor (a : ℂ) :
    scalar a 1 progression15Scalar = -(24*a^2*(a^2 + 1)) := by
  norm_num [progression15Scalar,scalar]
  ring

theorem progression15Used : ∀ t ∈ progression15Factors, t.2 ∈ table := by
  intro t h
  simp only [progression15Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  exact listed56

theorem progression15Power {a : ℂ} (u : Units a 1) :
    X 6 ^ 2 ∈ stage true a 1 6 := by
  refine member progression15Check (by decide) (by decide +kernel) ?_ progression15Used
  rw [progression15Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first]

theorem collisionPowers {a : ℂ} (u : Units a 1) (good : a^2 ≠ 11) :
    PowerWitness (forms true a 1) minusCollisionSection.readings minusCollisionSection.powers := by
  intro i
  fin_cases i
  exact progression9Power u
  exact progression4Power u
  exact progression8Power u
  exact progression7Power u
  exact progression11Power u
  exact progression14Power u good
  exact progression15Power u

end Ericksen.AppendixJ.Minus
