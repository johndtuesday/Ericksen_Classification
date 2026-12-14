import AppendixJ.ScaleIncidence

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
variable {K M N : Type*} [Field K] [Fintype M] [Fintype N]
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- A nonzero rational reading can be kept nonzero at a closed point
without losing any polynomial equation of the field-valued point. -/
theorem closed_specialization (φ : P →+* K) (a : P) (nz : φ a ≠ 0) :
    ∃ y : Fin 17 → ℂ, RingHom.ker φ ≤ RingHom.ker (eval y) ∧ eval y a ≠ 0 := by
  by_contra! all
  have mem : a ∈ vanishingIdeal (zeroLocus (RingHom.ker φ)) := by
    intro y hy
    exact all y (fun p hp => hy p hp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  obtain ⟨n,h⟩ := mem
  have e := RingHom.mem_ker.mp h
  rw [map_pow] at e
  exact (pow_ne_zero n nz) e

/-- A specialization can decrease the matrix rank. -/
theorem specialization_rank_le (B : Matrix M N P) (φ : P →+* K)
    (y : Fin 17 → ℂ) (special : RingHom.ker φ ≤ RingHom.ker (eval y)) :
    (B.map (eval y)).rank ≤ (B.map φ).rank := by
  obtain ⟨r,c,nz⟩ := exists_rank_minor (B.map (eval y))
  apply rank_ge_of_minor _ r c
  intro zero
  have e : φ (B.submatrix r c).det = 0 := (φ.map_det _).trans zero
  exact nz (((eval y).map_det (B.submatrix r c)).symm.trans
    (RingHom.mem_ker.mp (special (RingHom.mem_ker.mpr e))))

/-- Preserve one full minor and a specified open condition. This
works on a normalized slice even if its field map has a kernel. -/
theorem closed_rank_specialization (B : Matrix M N P) (φ : P →+* K)
    (a : P) (nz : φ a ≠ 0) :
    ∃ y : Fin 17 → ℂ, RingHom.ker φ ≤ RingHom.ker (eval y) ∧ eval y a ≠ 0 ∧
      (B.map (eval y)).rank = (B.map φ).rank := by
  obtain ⟨r,c,d⟩ := exists_rank_minor (B.map φ)
  have nd : φ (B.submatrix r c).det ≠ 0 := by rw [φ.map_det]; exact d
  obtain ⟨y,sp,n⟩ := closed_specialization φ _ ((map_mul φ a _).symm ▸ mul_ne_zero nz nd :
    φ (a * (B.submatrix r c).det) ≠ 0)
  rw [map_mul] at n
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp n
  rw [(eval y).map_det] at nb
  exact ⟨y,sp,na,le_antisymm (specialization_rank_le B φ y sp)
    (rank_ge_of_minor _ r c nb)⟩

theorem constant_rank_at_field_point (I : Ideal P) (B : Matrix M N P) (φ : P →+* K)
    (hit : I ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0) (d : ℕ)
    (fixed : ∀ y ∈ zeroLocus I, y ≠ 0 → (B.map (eval y)).rank = d) :
    (B.map φ).rank = d := by
  obtain ⟨i,ni⟩ := off
  obtain ⟨y,sp,n,e⟩ := closed_rank_specialization B φ _ ni
  rw [eval_X] at n
  have hy : y ∈ zeroLocus I := fun p hp => (hit.trans sp) hp
  exact e.symm.trans (fixed y hy (fun z => n (congrFun z i)))

end Ericksen.AppendixJ
