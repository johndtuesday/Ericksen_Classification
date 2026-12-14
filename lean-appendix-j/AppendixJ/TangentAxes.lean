import AppendixJ.MinorRank

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open Matrix Module LinearMap
variable {K I N V : Type*} [Field K] [Fintype N] {m : ℕ}

theorem full_columns (M : Matrix I N K) :
    M.rank = Fintype.card N ↔ Function.Injective M.mulVec := by
  rw [Matrix.mulVec_injective_iff,rank_eq_finrank_span_cols]
  rw [eq_comm,linearIndependent_iff_card_eq_finrank_span]
  rfl

/-- An injective reading of a finite dimensional space has a subsystem
of exactly the dimension that still separates vectors. -/
theorem choose_readings [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →ₗ[K] (N → K)) (inj : Function.Injective F) (dim : finrank K V = m) :
    ∃ s : Fin m → N, ∀ v : V, (∀ j, F v (s j) = 0) → v = 0 := by
  classical
  subst m
  let e := (finBasis K V).equivFun.symm
  let H := F.comp e.toLinearMap
  let M := LinearMap.toMatrix' H
  have act (v) : M *ᵥ v = F (e v) := by
    rw [← Matrix.toLin'_apply]
    simp only [M,Matrix.toLin'_toMatrix']
    rfl
  have rank : M.rank = finrank K V := by
    refine (full_columns M).mpr ?_ |>.trans (Fintype.card_fin _)
    intro u v h
    rw [act,act] at h
    exact e.injective (inj h)
  obtain ⟨r,hr⟩ := select_rank_rows M
  let s := r ∘ finCongr rank.symm
  have ind : LinearIndependent K (M.submatrix s _root_.id).row :=
    hr.comp _ (finCongr rank.symm).injective
  have unit := linearIndependent_rows_iff_isUnit.mp ind
  refine ⟨s,fun v zero => ?_⟩
  have z : (M.submatrix s _root_.id) *ᵥ e.symm v = 0 := by
    funext j
    change (M *ᵥ e.symm v) (s j) = 0
    rw [act,e.apply_symm_apply]
    exact zero j
  exact e.symm.injective ((mulVec_injective_iff_isUnit.mpr unit)
    (by rw [z,map_zero,mulVec_zero]))

/-- Coordinate readings on the slice where the weight-one coordinate p
is fixed. No rank assumption on the spatial fields enters this test. -/
def SeparatesSlice (M : Matrix I N K) (p : N) (s : Fin m → N) : Prop :=
  ∀ v, M *ᵥ v = 0 → v p = 0 → (∀ j, v (s j) = 0) → v = 0

noncomputable def tangentPivot (M : Matrix I N K) (p : N) : ker M.mulVecLin →ₗ[K] K :=
  (LinearMap.proj p).comp (ker M.mulVecLin).subtype

theorem tangent_count (M : Matrix I N K) (p : N) (e : N → K)
    (he : M *ᵥ e = 0) (one : e p = 1) :
    M.rank + (finrank K (ker (tangentPivot M p)) + 1) = Fintype.card N := by
  have sur : Function.Surjective (tangentPivot M p) := by
    intro a
    refine ⟨a • (⟨e,he⟩ : ker M.mulVecLin),?_⟩
    change a * e p = a
    rw [one,mul_one]
  have h := (tangentPivot M p).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_self,add_comm] at h
  rw [h,← finrank_pi K]
  exact M.mulVecLin.finrank_range_add_finrank_ker

theorem slice_axes_exist (M : Matrix I N K) (p : N)
    (dim : finrank K (ker (tangentPivot M p)) = m) :
    ∃ s : Fin m → N, SeparatesSlice M p s := by
  let F := (ker M.mulVecLin).subtype.comp (ker (tangentPivot M p)).subtype
  obtain ⟨s,h⟩ := choose_readings (K := K) (N := N) (V := ↥(ker (tangentPivot M p))) F
    (fun _ _ h => Subtype.ext (Subtype.ext h)) dim
  refine ⟨s,fun v hv vp z => ?_⟩
  exact congrArg (fun u => F u) (h ⟨⟨v,hv⟩,vp⟩ z) |>.trans (map_zero F)

/-- The inverse coordinate differentials on the normalized tangent space. -/
theorem slice_lifts {M : Matrix I N K} {p : N} {s : Fin m → N}
    (dim : finrank K (ker (tangentPivot M p)) = m) (sep : SeparatesSlice M p s) :
    ∃ H : Matrix N (Fin m) K, (∀ j, M *ᵥ H.col j = 0) ∧
      (∀ j, H p j = 0) ∧ ∀ i j, H (s i) j = (Pi.single j 1 : Fin m → K) i := by
  let F := (ker M.mulVecLin).subtype.comp (ker (tangentPivot M p)).subtype
  let L := (LinearMap.funLeft K K s).comp F
  have inj : Function.Injective L := by
    intro v w eq
    have hv : L (v-w) = 0 := funext fun j => sub_eq_zero.mpr (congrFun eq j)
    apply sub_eq_zero.mp
    exact Subtype.ext (Subtype.ext (sep (F (v-w)) (v-w).val.property (v-w).property
      (fun j => congrFun hv j)))
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
      (V := ↥(ker (tangentPivot M p))) (V₂ := Fin m → K) (f := L)
      (dim.trans (show m = finrank K (Fin m → K) by rw [finrank_pi,Fintype.card_fin]))).mp inj
  choose v hv using fun j : Fin m => sur (Pi.single j 1)
  exact ⟨fun i j => F (v j) i,fun j => (v j).val.property,fun j => (v j).property,
    fun i j => congrFun (hv j) i⟩

end Ericksen.AppendixJ
