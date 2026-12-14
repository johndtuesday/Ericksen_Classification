import AppendixJ.SweepSpecialize
import AppendixJ.SectionApproximation

namespace Ericksen.AppendixJ.Sweep
open MvPolynomial Section Filter Topology
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The extension of the ideal of the origin in the fibre. -/
def normalIdeal : Ideal P := (vars 17).map (freeze 0)

theorem fixed (t : ℂ) (p : P) : freeze 0 (freeze t p) = freeze t p := by
  have h : (freeze 0).comp (freeze t) = freeze t := by
    apply algHom_ext
    intro i
    by_cases hi : i = 0 <;> simp [AlgHom.comp_apply,freeze_X,hi,freeze_C]
  exact DFunLike.congr_fun h p

theorem to_normal {d : ℕ} {p : P} (h : p ∈ vars 17 ^ d) :
    freeze 0 p ∈ normalIdeal ^ d := by
  rw [normalIdeal,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem of_fibres {d : ℕ} {p : P}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), freeze t p ∈ vars 17 ^ d) : p ∈ normalIdeal ^ d := by
  apply recover
  filter_upwards [h] with t ht
  simpa only [fixed] using to_normal ht

theorem variable_mem (i : Fin 17) : X i ∈ vars 17 :=
  Ideal.subset_span (Set.mem_range_self i)

theorem changes (p : P) : p - freeze 0 p ∈ vars 17 := by
  have r : ∀ i : Fin 17, (X i : P) - (if i = 0 then C (0:ℂ) else X i) ∈ vars 17 := by
    intro i
    split <;> simp [variable_mem]
  have h := polynomial_readings_congr _ _ _ r p
  rw [aeval_X_left,AlgHom.id_apply,aeval_eq_bind₁] at h
  exact h

theorem no_constant (p : P) : p - C (constantCoeff p) ∈ vars 17 := by
  have h := polynomial_readings_congr (vars 17) X (fun _ => (0:P))
    (by intro i; simpa using variable_mem i) p
  rw [aeval_X_left,AlgHom.id_apply,aeval_zero'] at h
  exact h

theorem lower (p : P) : constantCoeff (freeze 0 p) = constantCoeff p := by
  have h : constantCoeff.comp (freeze 0).toRingHom = (constantCoeff : P →+* ℂ) := by
    apply ringHom_ext
    · intro r; simp [freeze_C]
    intro i; by_cases hi : i = 0 <;> simp [freeze_X,hi]
  exact DFunLike.congr_fun h p

/-- At degree d in the normals, freezing the angle changes the leading
part by an element of the maximal ideal times the dth normal power. -/
theorem difference {d : ℕ} {p : P} (h : p ∈ normalIdeal ^ d) :
    p - freeze 0 p ∈ vars 17 * normalIdeal ^ d := by
  rw [normalIdeal,← Ideal.map_pow,Ideal.map] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,_,rfl⟩ := hx
    simp [fixed]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  | smul r x hx ih =>
    rw [smul_eq_mul,map_mul]
    have h : x ∈ normalIdeal ^ d := by
      rw [normalIdeal,← Ideal.map_pow,Ideal.map]
      exact hx
    convert (vars 17 * normalIdeal ^ d).add_mem (Ideal.mul_mem_mul (changes r) h)
      ((vars 17 * normalIdeal ^ d).mul_mem_left (freeze 0 r) ih) using 1
    ring

/-- Remove a denominator only after establishing the correct normal
order of the numerator. -/
theorem peel {d : ℕ} {K : Ideal P} {p r g : P}
    (order : p ∈ normalIdeal ^ d) (hp : p ∈ K)
    (central : freeze 0 p = r*g) (unit : constantCoeff r ≠ 0)
    (hg : g ∈ normalIdeal ^ d) : g ∈ K ⊔ vars 17 * normalIdeal ^ d := by
  let J := K ⊔ vars 17 * normalIdeal ^ d
  have left : K ≤ J := le_sup_left
  have right : vars 17 * normalIdeal ^ d ≤ J := le_sup_right
  have val := J.sub_mem (left hp) (right (difference order))
  rw [sub_sub_cancel,central] at val
  have v := J.sub_mem val (right (Ideal.mul_mem_mul (no_constant r) hg))
  rw [sub_mul,sub_sub_cancel] at v
  exact J.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr unit).map C) |>.mp v

end
end Ericksen.AppendixJ.Sweep
