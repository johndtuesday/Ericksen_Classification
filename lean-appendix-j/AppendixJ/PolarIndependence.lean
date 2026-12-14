import AppendixJ.PolarCorrection
import AppendixJ.PolarSpan
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

def picked (s u : ℝ) (a : ℂ) (j : Fin 7) := bind₁ cutVar (raw s u a (selected j))
def block (s u : ℝ) (a : ℂ) (i : Fin 6) := bind₁ cutVar (raw s u a (cubicIndices i))

variable {s u : ℝ} {a : ℂ}

theorem as_adjust (v : Fin 214 → F) :
    corrected s u a v ∘ cubicIndices = adjust (picked s u a) (block s u a) (v ∘ cubicIndices) := by
  funext i
  simp only [Function.comp_apply,corrected,adjust,mixture,picked,block,map_sub,map_sum,map_mul,
    bind₁_C_right]

theorem solved_profile (s u a : ℂ) (x : F) (j : Fin 7) :
    sample 1 (insertSolved ℂ x) (bind₁ cutVar (linearPart s u a j)) =
      (weights (ratio s u) j)⁻¹ * jac s u a x j := by
  rw [linearPart,map_mul,bind₁_C_right,sample_scale]
  congr 1
  let z := insertSolved ℂ x
  let H := (ray z).toRingHom.comp (bind₁ cutVar).toRingHom
  have hc (b : ℂ) : H (C b) = Polynomial.C b := by simp [H,ray]
  have he : H ∘ X = (Polynomial.X : Polynomial ℂ) • (Polynomial.C ∘ z) := by
    funext i
    simp only [H,Function.comp_apply,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,bind₁_X_right,Pi.smul_apply,smul_eq_mul]
    unfold cutVar
    split_ifs with e
    · rcases e with rfl|rfl|rfl <;> simp [z,insertSolved]
    · rw [ray,aeval_X,mul_comm]
  have e := profile_map H a (gap s u) (Pivot.scale s u) (ratio s u) u j
  simp only [hc,he] at e
  let A := system (Polynomial.C a) (Polynomial.C (gap s u)) (Polynomial.C (Pivot.scale s u))
    (Polynomial.C (ratio s u)) (Polynomial.C u)
  have eq : A (Polynomial.C ∘ z) j = Polynomial.C (jac s u a x j) := by
    fin_cases j <;> simp [A,system,profile,Pivot.first,delta,jac,z,map_ofNat]
  change Polynomial.coeff (H _) 1 = _
  change H _ = A ((Polynomial.X : Polynomial ℂ) • (Polynomial.C ∘ z)) j at e
  rw [e,map_smul,Pi.smul_apply,eq,smul_eq_mul,mul_comm,Polynomial.coeff_C_mul_X]
  simp

theorem independent (c : Chart s u a) (y : F) :
    ∃ z, ∀ i, sample 1 z (picked s u a i) = y i := by
  obtain ⟨x,e⟩ := invertible c (fun j => weights (ratio s u) j * y j)
  refine ⟨insertSolved ℂ x,fun j => ?_⟩
  have h := cut_order (unscale c j)
  rw [map_sub] at h
  rw [picked,read_congr (d:=1) h,solved_profile,e,← mul_assoc,
    inv_mul_cancel₀ (Normal.weights_ne c j),one_mul]

theorem stable (c : Chart s u a) (v v' : Fin 214 → F) (b : Fin 6 → ℂ)
    (h : relation (corrected s u a v ∘ cubicIndices) b ∈ Section.vars 17 ^ 2)
    (h' : relation (corrected s u a v' ∘ cubicIndices) b ∈ Section.vars 17 ^ 2) :
    relation (corrected s u a v ∘ cubicIndices) b =
    relation (corrected s u a v' ∘ cubicIndices) b := by
  simp only [as_adjust] at h h' ⊢
  exact canonical _ _ _ _ _ (independent c) h h'

end
end Ericksen.AppendixJ.Polar
