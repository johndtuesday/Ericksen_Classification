import AppendixJ.NormalTrace
import AppendixJ.NormalColumns

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

local notation "Q" => Poly 7
local notation "J" => Section.vars 7

def onCut (Z : Fin 17 → Q) : Prop := Z 0 = 0 ∧ Z 1 = 0 ∧ Z 4 = 0

theorem cut_kill {Z : Fin 17 → Q} (hc : onCut Z) {p : P} (hp : p ∈ cuts) :
    bind₁ Z p = 0 := by
  have h : cuts ≤ RingHom.ker (bind₁ Z) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl) <;> simp [RingHom.mem_ker,hc.1,hc.2.1,hc.2.2]
  exact RingHom.mem_ker.mp (h hp)

theorem small_order {Z : Fin 17 → Q} (hc : onCut Z) (hz : ∀ i, Z i ∈ J)
    {p : P} (hp : p ∈ small) : bind₁ Z p ∈ J^2 := by
  obtain ⟨b,hb,r,hr,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,cut_kill hc hb,zero_add]
  simpa only [aeval_eq_bind₁] using order_eval hz hr

theorem small_gain {Z T : Fin 17 → Q} (hc : onCut Z) (tc : onCut T)
    (hz : ∀ i, Z i ∈ J) (ht : ∀ i, T i ∈ J)
    {n : ℕ} (close : ∀ i, Z i - T i ∈ J^n) {p : P} (hp : p ∈ small) :
    bind₁ Z p - bind₁ T p ∈ J^(n+1) := by
  obtain ⟨b,hb,r,hr,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,map_add,cut_kill hc hb,cut_kill tc hb,zero_add,zero_add]
  simpa only [aeval_eq_bind₁] using quadratic_gain hz ht close hr

def values (s u : ℝ) (a : ℂ) (Z : Fin 17 → Q) (i : Fin 7) : Q :=
  C (weights (ratio s u) i) * bind₁ Z (raw s u a (selected i))

def rest (s u : ℝ) (a : ℂ) (i : Fin 7) : P :=
  C (weights (ratio s u) i) * raw s u a (selected i) -
    profile (C a) (C (gap s u)) (C (Pivot.scale s u)) (C (ratio s u)) (C u) X i

theorem rest_eq (s u : ℝ) (a : ℂ) (Z : Fin 17 → Q) (i) :
    bind₁ Z (rest s u a i) = values s u a Z i - panel s u a Z i := by
  have h := profile_map (bind₁ Z).toRingHom a (gap s u) (Pivot.scale s u) (ratio s u) u i
  have e : bind₁ Z ∘ X = Z := funext (bind₁_X_right Z)
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,bind₁_C_right,e] at h
  rw [rest,map_sub,map_mul,bind₁_C_right,h]
  rfl

theorem tangent_cut (s u a : ℂ) : onCut (tangent s u a) := ⟨rfl,rfl,rfl⟩

variable {s u : ℝ} {a : ℂ} (c : Chart s u a)
include c

theorem tangent_order (i : Fin 7) : values s u a (tangent s u a) i ∈ J^2 := by
  have h := small_order (tangent_cut s u a) (centered _ _ _)
    (show rest s u a i ∈ small from full_trace c.spec i)
  rwa [rest_eq,panel_tangent c,Pi.zero_apply,sub_zero] at h

theorem weights_ne (i : Fin 7) : weights (ratio s u) i ≠ 0 := by
  fin_cases i <;> simp [weights,c.p]

end
end Ericksen.AppendixJ.Normal
