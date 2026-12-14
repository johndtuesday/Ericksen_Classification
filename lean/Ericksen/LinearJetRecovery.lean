import Ericksen.FrameRecovery
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Ericksen.Plane
noncomputable section
open Frame

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- Sparse reconstruction rows commute with every real-linear map. -/
theorem linear_jet_row {n : ℕ} (f : A →ₗ[ℝ] B) (a : Row n) (v : Fin n → A) :
    f (row a v)=row a (fun k=>f (v k)) := by
  induction a with
  | nil => simp [row]
  | cons h t ih => obtain ⟨j,c⟩:=h; simp [row,ih]

/-- The second reconstruction operator commutes with linear readings. -/
theorem linear_second_rows (f : A →ₗ[ℝ] B) (r : ℝ) (v : Fin 18 → A) (s : Fin 27) :
    f (secondRows r v s)=secondRows r (fun k=>f (v k)) s := by
  simp only [secondRows,map_sub,linear_jet_row]

/-- All 99 third reconstruction rows commute with linear readings. -/
theorem linear_third_rows (f : A →ₗ[ℝ] B) (r : ℝ) (v : Fin 54 → A) (s : Fin 99) :
    f (thirdRows r v s)=thirdRows r (fun k=>f (v k)) s := by
  induction s using @Fin.addCases 81 18
  · simp [thirdRows,linear_second_rows]
  · simp [thirdRows]

private theorem separate (x y : A) (h : ∀ f : A →ₗ[ℝ] ℝ,f x=f y) : x=y := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (fun f=>by rw [map_sub,h,sub_self])

/-- With the two spectral pivot units, second recovery holds in every real
vector space, including the complex compatibility coordinate ring. -/
theorem module_second_recovery (r : ℝ) (nr : r≠0) (ng : r+1≠0) (v : Fin 18 → A) :
    secondSolve r (secondRows r v) (fun j=>v (tSlot j))=v := by
  funext k
  apply separate
  intro f
  simpa only [secondSolve,map_add,linear_jet_row,linear_second_rows] using
    congrFun (second_recovery r nr ng (fun j=>f (v j))) k

/-- The unique third reconstruction also extends to every real vector space. -/
theorem module_third_recovery (r : ℝ) (nr : r≠0) (ng : r+1≠0) (v : Fin 54 → A) :
    thirdSolve r (thirdRows r v)=v := by
  funext k
  apply separate
  intro f
  simpa only [thirdSolve,linear_jet_row,linear_third_rows] using
    congrFun (third_recovery r nr ng (fun j=>f (v j))) k

/-- The two free tau columns lie in the second symbol kernel for arbitrary vector values. -/
theorem module_second_kernel (r : ℝ) (t : Fin 2 → A) :
    secondRows r (fun j=>row (zRow r j) t)=0 := by
  funext k
  apply separate
  intro f
  simpa only [Pi.zero_apply,map_zero,linear_second_rows,linear_jet_row] using
    congrFun (second_kernel r (fun j=>f (t j))) k

end
end Ericksen.Plane
