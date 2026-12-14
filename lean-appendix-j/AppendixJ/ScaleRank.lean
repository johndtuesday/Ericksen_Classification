import AppendixJ.ScaleProjection

namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K X : Type*} [Field K] {m : ℕ}
variable {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K} {h p : Fin 3 → K}

/-- A rational Euler lift divided by the scale coefficient is a local
Euler lift. This is the sign of the weight used to rule out rank three. -/
theorem local_proper_lift (S : ScaleAtlas K X m) (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1)
    (x : X) :
    spatialRows (localProjected S A x) (localVertical S A h x) *ᵥ ((S.σ x)⁻¹ • p) =
      (fun i => match i with | none => (1 : K) | some _ => 0) := by
  funext i
  cases i with
  | none =>
    change localVertical S A h x ⬝ᵥ _ = 1
    rw [dotProduct_smul,smul_eq_mul,vertical_action,ver,hor,dotProduct_zero,sub_zero,
      mul_one,inv_mul_cancel₀ (S.nz x)]
  | some i =>
    change (localProjected S A x *ᵥ _) i = 0
    rw [mulVec_smul,projected_action,hor,mulVec_zero,smul_zero,smul_zero]
    rfl

theorem full_rank_regular (rk : ScaleRanks S A h) (three : (spatialRows A h).rank = 3)
    (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1) (x : X) (i : Fin 3) :
    (S.σ x)⁻¹ * p i ∈ S.O x := by
  obtain ⟨r,P⟩ := rk.full three x
  refine pivot_solution_regular P ((S.σ x)⁻¹ • p) ?_ i
  intro j
  change (spatialRows (localProjected S A x) (localVertical S A h x) *ᵥ _) (r j) ∈ _
  rw [local_proper_lift S hor ver]
  cases r j
  · exact (S.O x).one_mem
  · exact (S.O x).zero_mem

theorem scale_rank_bound (top : ScaleTop S) (rk : ScaleRanks S A h)
    (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1) : (spatialRows A h).rank ≤ 2 := by
  have a := (spatialRows A h).rank_le_card_width
  have b := (spatialRows A h).rank_le_card_height
  simp only [Fintype.card_option,Fintype.card_fin] at a b
  by_contra hi
  have three : (spatialRows A h).rank = 3 := by omega
  have zero : p = 0 := funext fun i =>
    scale_negative_section S top (by omega) (p i) (fun x => full_rank_regular rk three hor ver x i)
  rw [zero,dotProduct_zero] at ver
  exact zero_ne_one ver

/-- Positive rank forces two independent vertical directions in the
generic three-dimensional space of spatial coefficients. -/
theorem scale_two_generators (top : ScaleTop S) (rk : ScaleRanks S A h)
    (positive : 0 < (spatialRows A h).rank) :
    (spatialRows A h).rank ≤ 2 ∧
    ∃ p v : Fin 3 → K, A *ᵥ p = 0 ∧ h ⬝ᵥ p = 1 ∧ A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧
      v ≠ 0 ∧ ∀ a b : K, a • v + b • p = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨p,hp,ep⟩ := scale_lift S A h top rk positive
  have low := scale_rank_bound top rk hp ep
  let F := spatialRows A h
  have d := F.mulVecLin.finrank_range_add_finrank_ker
  change (spatialRows A h).rank + _ = _ at d
  simp only [finrank_pi,Fintype.card_fin] at d
  haveI : Nontrivial (ker F.mulVecLin) := finrank_pos_iff.mp (show 0 <
      finrank K (ker F.mulVecLin) by omega)
  obtain ⟨w,nw⟩ := exists_ne (0 : ker F.mulVecLin)
  have nz : w.val ≠ 0 := fun e => nw (Subtype.ext e)
  obtain ⟨hv,ev⟩ := (spatial_rows_apply A h w.val).mp (mem_ker.mp w.property)
  refine ⟨low,p,w.val,hp,ep,hv,ev,nz,?_⟩
  intro a b eq
  have f := congrArg (fun z => h ⬝ᵥ z) eq
  simp only [dotProduct_add,dotProduct_smul,ev,ep,smul_zero,smul_eq_mul,mul_one,
    zero_add,dotProduct_zero] at f
  have fb : b = 0 := by simpa using f
  rw [fb,zero_smul,add_zero] at eq
  exact ⟨(smul_eq_zero.mp eq).resolve_right nz,fb⟩

end Ericksen.AppendixJ
