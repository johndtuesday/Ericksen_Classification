import AppendixJ.WedgeRegularity

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {K E X : Type} [Field K] [Field E] {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable {S : ScaleAtlas K X m} (C : ScaleCharts S)

noncomputable def pivotMatrix (p : J) : Sq :=
  Matrix.of fun i : I => if i.succ = p then C.γ 0 - C.γ p else C.γ p - C.γ i.succ

/-- Add a multiple of the pivot row to an arbitrary set of the
other rows. The pivot itself stays fixed. -/
theorem pivot_det_subtract (A : Sq) (k : I) (s : Finset I) (hk : k ∉ s) :
    (Matrix.of (fun i => if i ∈ s then A i - A k else A i)).det = A.det := by
  have app (v : I → W) (i : I) : Matrix.of v i = v i := rfl
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert j s hj ih =>
    let M : Sq := Matrix.of (fun i => if i ∈ s then A i - A k else A i)
    have ksj : k ∉ s := fun h => hk (Finset.mem_insert_of_mem h)
    have ne : j ≠ k := fun e => hk (by simp [e])
    have eq : Matrix.of (fun i => if i ∈ insert j s then A i - A k else A i) =
        M.updateRow j (M j + (-1 : K) • M k) := by
      funext i
      by_cases h : i = j
      · subst i
        rw [updateRow_self]
        simp [app,M,hj,ksj,sub_eq_add_neg]
      rw [updateRow_ne h]
      simp [app,M,h]
    rw [eq,det_updateRow_add_smul_self _ ne]
    exact ih ksj

theorem pivotMatrix_det (p : J) : (pivotMatrix C p).det = C.logVolume := by
  cases p using Fin.cases with
  | zero =>
    simp [pivotMatrix,ScaleCharts.logVolume]
  | succ k =>
    have app (v : I → W) (i : I) : Matrix.of v i = v i := rfl
    let A : Sq := Matrix.of (fun i : I => C.γ 0 - C.γ i.succ)
    have eq : pivotMatrix C k.succ =
        Matrix.of (fun i => if i ∈ Finset.univ.erase k then A i - A k else A i) := by
      funext i
      by_cases h : i = k
      · subst i; simp [app,pivotMatrix,A]
      simp [app,pivotMatrix,A,h]
    rw [eq,pivot_det_subtract A k _ (by simp)]
    rfl

theorem pivot_product {t : I → E} (ht : ∀ i, t i ≠ 0) (p : J) :
    (∏ i : I, chartRatio t p (Equiv.swap p 0 i.succ)) = overlapProduct t p p := by
  have e := Equiv.prod_comp (Equiv.swap p 0) (chartRatio t p)
  rw [Fin.prod_univ_succ,Equiv.swap_apply_right,chartRatio_self ht,one_mul,
    ← Finset.prod_erase_mul _ (chartRatio t p) (Finset.mem_univ p),chartRatio_self ht,mul_one] at e
  exact e

end Ericksen.AppendixJ
