import AppendixJ.LogBranchRow

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {B K : Type} [CommRing B] [Field K] [Algebra B K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (P : Ideal B) (Y : Matrix (Fin m) (Fin m) K)

theorem base_determinant (X : Sq) (h : ∀ i, X i ∈ Submodule.span B (Set.range Y)) :
    X.det ∈ Submodule.span B {Y.det} := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun B).mp (h i)
  let A : Matrix I I B := Matrix.of c
  have eq : X = (algebraMap B K).mapMatrix A * Y := by
    ext i j
    rw [← hc i,Finset.sum_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => Algebra.smul_def (c i k) (Y k j)
  rw [eq,det_mul,← RingHom.map_det,← Algebra.smul_def]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem prime_row_det (X : Sq) (j : I)
    (h : ∀ i, i ≠ j → X i ∈ Submodule.span B (Set.range Y)) {v : W}
    (hv : v ∈ P • Submodule.span B (Set.range Y)) :
    (X.updateRow j v).det ∈ P • Submodule.span B {Y.det} := by
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha x hx
    have det := base_determinant (B := B) Y (X.updateRow j x) (by
      intro i
      by_cases e : i = j
      · rw [e,updateRow_self]; exact hx
      rw [updateRow_ne e]; exact h i e)
    have sm : a • x = algebraMap B K a • x := by
      funext k; exact Algebra.smul_def a _
    rw [sm,det_updateRow_smul,← Algebra.smul_def]
    exact Submodule.smul_mem_smul ha det
  · intro x y hx hy
    rw [det_updateRow_add]; exact Submodule.add_mem _ hx hy

/-- Rows are either target rows or copies of the extra row. Two
copies give zero, so one factor always suffices. -/
theorem prime_det_basic (w : W) {g : B} (hg : g ∈ P)
    (hw : g • w ∈ P • Submodule.span B (Set.range Y)) (X : Sq)
    (h : ∀ i, X i ∈ Submodule.span B (Set.range Y) ∨ X i = w) :
    g • X.det ∈ P • Submodule.span B {Y.det} := by
  by_cases good : ∀ i, X i ∈ Submodule.span B (Set.range Y)
  · exact Submodule.smul_mem_smul hg (base_determinant Y X good)
  push_neg at good
  obtain ⟨j,hj⟩ := good
  have ej := (h j).resolve_left hj
  by_cases rest : ∀ i, i ≠ j → X i ∈ Submodule.span B (Set.range Y)
  · have det := prime_row_det P Y X j rest hw
    have sm : g • w = algebraMap B K g • w := by
      funext k; exact Algebra.smul_def g _
    rwa [sm,det_updateRow_smul,← ej,updateRow_eq_self,← Algebra.smul_def] at det
  push_neg at rest
  obtain ⟨i,ne,hi⟩ := rest
  rw [det_zero_of_row_eq ne (((h i).resolve_left hi).trans ej.symm),smul_zero]
  exact Submodule.zero_mem _

end Ericksen.AppendixJ
