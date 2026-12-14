import AppendixJ.MinusListed
import AppendixJ.MinusOff9
import AppendixJ.MinusOff4
import AppendixJ.MinusOff6
import AppendixJ.MinusOff7
import AppendixJ.MinusOff2
import AppendixJ.MinusOff14
import AppendixJ.MinusOff15

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ


theorem open9Factor (a r : ℂ) :
    scalar a r open9Scalar = -(30720*a^4*r^2*(a^2 + 1)^2*(a^2 + r)) := by
  norm_num [open9Scalar,scalar]
  ring

theorem open9Used : ∀ t ∈ open9Factors, t.2 ∈ table := by
  intro t h
  simp only [open9Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact listed5
  exact listed26
  exact listed37
  exact listed41
  exact listed47
  exact listed49
  exact listed105
  exact listed156
  exact listed171
  exact listed178
  exact listed179
  exact listed181
  exact listed182
  exact listed188

theorem open9Power {a r : ℂ} (u : Away a r) :
    X 0 ^ 2 ∈ stage false a r 0 := by
  refine member open9Check (by decide) (by decide +kernel) ?_ open9Used
  rw [open9Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open4Factor (a r : ℂ) :
    scalar a r open4Scalar = -(64*a^5*r*(a^2 + 1)*(a^4 + r)) := by
  norm_num [open4Scalar,scalar]
  ring

theorem open4Used : ∀ t ∈ open4Factors, t.2 ∈ table := by
  intro t h
  simp only [open4Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  exact listed32
  exact listed41
  exact listed79
  exact listed181
  exact listed182

theorem open4Power {a r : ℂ} (u : Away a r) :
    X 1 ^ 2 ∈ stage false a r 1 := by
  refine member open4Check (by decide) (by decide +kernel) ?_ open4Used
  rw [open4Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open6Factor (a r : ℂ) :
    scalar a r open6Scalar = -(8*r*(a^2 + 1)) := by
  norm_num [open6Scalar,scalar]
  ring

theorem open6Used : ∀ t ∈ open6Factors, t.2 ∈ table := by
  intro t h
  simp only [open6Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  exact listed32
  exact listed37

theorem open6Power {a r : ℂ} (u : Away a r) :
    X 2 ^ 2 ∈ stage false a r 2 := by
  refine member open6Check (by decide) (by decide +kernel) ?_ open6Used
  rw [open6Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open7Factor (a r : ℂ) :
    scalar a r open7Scalar = -(4*a^2*(r - 1)) := by
  norm_num [open7Scalar,scalar]
  ring

theorem open7Used : ∀ t ∈ open7Factors, t.2 ∈ table := by
  intro t h
  simp only [open7Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  exact listed41

theorem open7Power {a r : ℂ} (u : Away a r) :
    X 3 ^ 2 ∈ stage false a r 3 := by
  refine member open7Check (by decide) (by decide +kernel) ?_ open7Used
  rw [open7Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open2Factor (a r : ℂ) :
    scalar a r open2Scalar = -(12*a^6*r^2*(a^2 + 1)*(r - 1)^2) := by
  norm_num [open2Scalar,scalar]
  ring

theorem open2Used : ∀ t ∈ open2Factors, t.2 ∈ table := by
  intro t h
  simp only [open2Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact listed3
  exact listed3
  exact listed3
  exact listed3
  exact listed3
  exact listed56
  exact listed178
  exact listed178

theorem open2Power {a r : ℂ} (u : Away a r) :
    X 4 ^ 4 ∈ stage false a r 4 := by
  refine member open2Check (by decide) (by decide +kernel) ?_ open2Used
  rw [open2Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open14Factor (a r : ℂ) :
    scalar a r open14Scalar = -(4*a^2*r^2*(a^2 + r)) := by
  norm_num [open14Scalar,scalar]
  ring

theorem open14Used : ∀ t ∈ open14Factors, t.2 ∈ table := by
  intro t h
  simp only [open14Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  exact listed56
  exact listed178

theorem open14Power {a r : ℂ} (u : Away a r) :
    X 5 ^ 3 ∈ stage false a r 5 := by
  refine member open14Check (by decide) (by decide +kernel) ?_ open14Used
  rw [open14Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem open15Factor (a r : ℂ) :
    scalar a r open15Scalar = -(24*a^2*r^2*(a^2 + r)) := by
  norm_num [open15Scalar,scalar]
  ring

theorem open15Used : ∀ t ∈ open15Factors, t.2 ∈ table := by
  intro t h
  simp only [open15Factors,List.mem_cons,List.not_mem_nil,or_false] at h
  subst t
  exact listed56

theorem open15Power {a r : ℂ} (u : Away a r) :
    X 6 ^ 2 ∈ stage false a r 6 := by
  refine member open15Check (by decide) (by decide +kernel) ?_ open15Used
  rw [open15Factor,neg_ne_zero]
  simp [mul_eq_zero,u.angle,u.first,u.second,u.scale,u.simple,u.distinct]

theorem ordinaryPowers {a r : ℂ} (u : Away a r) :
    PowerWitness (forms false a r) minusSection.readings minusSection.powers := by
  intro i
  fin_cases i
  exact open9Power u
  exact open4Power u
  exact open6Power u
  exact open7Power u
  exact open2Power u
  exact open14Power u
  exact open15Power u

end Ericksen.AppendixJ.Minus
