import AppendixJ.PivotBound

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {B : Type} [CommRing B]

/-- The linear parts, including the three row scalings, before any
choice of the seven dependent coordinates. -/
def system (a m h p u : B) : (Fin 17 → B) →ₗ[B] (Fin 7 → B) where
  toFun := profile a m h p u
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [profile,Pivot.first,delta] <;> ring
  map_smul' := by
    intro c x
    funext i
    fin_cases i <;> simp [profile,Pivot.first,delta] <;> ring

def insertSolved (B : Type) [CommRing B] : (Fin 7 → B) →ₗ[B] (Fin 17 → B) where
  toFun x := ![0,0,0,x 0,0,x 1,0,0,x 2,0,x 3,0,x 4,0,x 5,0,x 6]
  map_add' := by intro x y; funext i; fin_cases i <;> simp
  map_smul' := by intro c x; funext i; fin_cases i <;> simp

theorem free_zero (z : Fin 7 → B) : insertSolved B z ∘ collisionSlots.free = 0 := by
  funext i
  fin_cases i <;> rfl

theorem solved_read (z : Fin 7 → B) : insertSolved B z ∘ collisionSlots.solved = z := by
  funext i
  fin_cases i <;> rfl

def jac (s u a : ℂ) :=
  (system a (gap s u) (Pivot.scale s u) (ratio s u) u).comp (insertSolved ℂ)

variable {s u a : ℂ} (c : Chart s u a)
include c

theorem nonsingular : Function.Injective (jac s u a) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have h := solve (isUnit_iff_ne_zero.mpr (show (2:ℂ) ≠ 0 by norm_num)) (isUnit_iff_ne_zero.mpr c.nz)
    (isUnit_iff_ne_zero.mpr c.m) (isUnit_iff_ne_zero.mpr c.h) (isUnit_iff_ne_zero.mpr c.p)
    (isUnit_iff_ne_zero.mpr c.spec.u0) (isUnit_iff_ne_zero.mpr c.plus)
    (isUnit_iff_ne_zero.mpr c.minus) (mul_inv_cancel₀ (pow_ne_zero 2 c.nz))
    (mul_inv_cancel₀ (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) c.minus))
    (z := insertSolved ℂ z) rfl rfl rfl (fun i => congrFun hz i)
  rw [free_zero] at h
  have e : insertSolved ℂ z = 0 := by
    rw [h]
    funext i
    fin_cases i <;> simp [linear]
  rw [← solved_read z,e]
  rfl

theorem invertible : Function.Surjective (jac s u a) :=
  LinearMap.injective_iff_surjective.mp (nonsingular c)

omit c in
def IsInverse (s u a : ℂ) (v : Fin 7 → Fin 7 → ℂ) : Prop :=
  ∀ i, jac s u a (v i) = Pi.single i 1

theorem inverse_exists : ∃ v, IsInverse s u a v := by
  choose v hv using fun i : Fin 7 => invertible c (Pi.single i 1)
  exact ⟨v,hv⟩

omit c in
theorem inverse_unique {v w : Fin 7 → Fin 7 → ℂ} (c' : Chart s u a)
    (hv : IsInverse s u a v) (hw : IsInverse s u a w) : v = w :=
  funext fun i => nonsingular c' ((hv i).trans (hw i).symm)

end
end Ericksen.AppendixJ.Normal
