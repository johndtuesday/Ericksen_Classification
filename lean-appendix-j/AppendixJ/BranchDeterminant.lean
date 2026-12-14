import AppendixJ.PrimeDeterminant

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {B K : Type} [CommRing B] [Field K] [Algebra B K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (P : Ideal B) (Y : Matrix (Fin m) (Fin m) K)

theorem prime_det_expand (w : W) {g : B} (hg : g ∈ P)
    (hw : g • w ∈ P • Submodule.span B (Set.range Y)) (X : Sq) (s : Finset I)
    (h : ∀ i ∈ s, ∃ r : B, X i - r • w ∈ Submodule.span B (Set.range Y))
    (fixed : ∀ i ∉ s, X i ∈ Submodule.span B (Set.range Y) ∨ X i = w) :
    g • X.det ∈ P • Submodule.span B {Y.det} := by
  induction s using Finset.induction_on generalizing X with
  | empty => exact prime_det_basic P Y w hg hw X (fun i => fixed i (by simp))
  | @insert j s hj ih =>
    have step (v : W) (hv : v ∈ Submodule.span B (Set.range Y) ∨ v = w) :
        g • (X.updateRow j v).det ∈ P • Submodule.span B {Y.det} := by
      apply ih
      · intro i hi
        rw [updateRow_ne (show i ≠ j from fun e => hj (e ▸ hi))]
        exact h _ (Finset.mem_insert_of_mem hi)
      · intro i hi
        by_cases e : i = j
        · rw [e,updateRow_self]; exact hv
        rw [updateRow_ne e]
        exact fixed i (by simp [e,hi])
    obtain ⟨r,hr⟩ := h j (Finset.mem_insert_self _ _)
    have hv := step _ (Or.inl hr)
    have hw' := step w (Or.inr rfl)
    have eq : X = X.updateRow j ((X j - r • w) + algebraMap B K r • w) := by
      have sm : r • w = algebraMap B K r • w := by
        funext k; exact Algebra.smul_def r _
      rw [sm,sub_add_cancel,updateRow_eq_self]
    have sum := Submodule.add_mem _ hv (Submodule.smul_mem _ r hw')
    rw [eq,det_updateRow_add,det_updateRow_smul,smul_add,← Algebra.smul_def,smul_comm g r]
    exact sum

/-- A denominator c clears the whole differentiated chart. Its m-th
power clears every determinant of size m. -/
theorem branch_det [hP : P.IsPrime] (w : W) {f u c : B}
    (hf : f ∈ P) (hu : u ∉ P) (hc : c ∉ P)
    (hw : (u*f) • w ∈ P • Submodule.span B (Set.range Y)) (X : Sq)
    (h : ∀ i, ∃ r : B, c • X i - r • w ∈ Submodule.span B (Set.range Y)) :
    ∃ a b : B, a ∉ P ∧ b ∈ P ∧ (a*f) • X.det = b • Y.det := by
  let A : Sq := Matrix.of fun i => c • X i
  have e : A.det = algebraMap B K c ^ m * X.det := by
    have he : A = Matrix.of (fun i j => algebraMap B K c * X i j) := by
      ext i j; exact Algebra.smul_def c _
    rw [he,det_mul_column (fun _ => algebraMap B K c) X]
    simp
  have reg := prime_det_expand P Y w (P.mul_mem_left u hf) hw A Finset.univ
    (fun i _ => h i) (by simp)
  obtain ⟨b,hb,eq⟩ := Submodule.mem_smul_span_singleton.mp reg
  refine ⟨u*c^m,b,fun hbad => hc (hP.mem_of_pow_mem m ((hP.mem_or_mem hbad).resolve_left hu)),hb,?_⟩
  rw [eq,e,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,map_mul,map_pow]
  ring

end Ericksen.AppendixJ
