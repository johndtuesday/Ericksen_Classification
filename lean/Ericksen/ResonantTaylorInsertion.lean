import Ericksen.HomogeneousChartRemainder

namespace Ericksen.Plane.CylinderModes
noncomputable section
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert a bilinear velocity into the first argument of a multilinear coefficient. -/
def insertFirst {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) : D [×(m+2)]→L[ℝ] E :=
  let B := (ContinuousLinearMap.compL ℝ D D (D [×m]→L[ℝ] E) P.curryLeft).comp N
  let V := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => D) E).symm
  (V.toContinuousLinearEquiv.toContinuousLinearMap.comp B).uncurryLeft

theorem insertFirst_diagonal {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) (v : D) :
    homogeneousValue (insertFirst N P) v=P (Fin.cons (N v v) (fun _ => v)) := rfl

theorem insertFirst_norm {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) :
    ‖insertFirst N P‖≤‖P‖*‖N‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let y : Fin (m+1) → D := Fin.cons (N (v 0) (v 1)) (Fin.tail (Fin.tail v))
  change ‖P y‖≤_
  apply (P.le_opNorm y).trans
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => ‖v i‖),Fin.prod_univ_succ (fun i => ‖v i.succ‖)]
  simp only [y,Fin.cons_zero,Fin.cons_succ,Fin.tail]
  have h := N.le_opNorm₂ (v 0) (v 1)
  calc
    _ ≤ ‖P‖*((‖N‖*‖v 0‖*‖v 1‖)*∏ i : Fin m, ‖v i.succ.succ‖) := by gcongr
    _ = _ := by rw [show (Fin.succ (0 : Fin (m+1)))=(1:Fin (m+2)) by rfl]; ring

def quadraticInsertion {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) : D [×(m+2)]→L[ℝ] E :=
  ∑ i : Fin (m+1),insertFirst N (P.domDomCongr (Equiv.swap 0 i))

theorem quadraticInsertion_value {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) (v : D) :
    homogeneousValue (quadraticInsertion N P) v=fderiv ℝ (homogeneousValue P) v (N v v) := by
  classical
  rw [homogeneous_derivative]
  simp only [homogeneousValue,quadraticInsertion,ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show insertFirst N (P.domDomCongr (Equiv.swap 0 i)) (fun _ => v)=_ from insertFirst_diagonal N _ v]
  change P ((Fin.cons (N v v) (fun _ => v)) ∘ Equiv.swap 0 i)=_
  apply congrArg P
  funext j
  change Fin.cons (α:=fun _ : Fin (m+1) => D) (N v v) (fun _ => v) ((Equiv.swap 0 i) j)=Function.update (fun _ => v) i (N v v) j
  by_cases h : j=i
  · subst j; simp
  · rw [Function.update_of_ne h]
    have nz : Equiv.swap 0 i j≠0 := by simpa [Equiv.apply_eq_iff_eq_symm_apply] using h
    generalize he : Equiv.swap 0 i j=a at *
    exact Fin.cases (fun h0 => (h0 rfl).elim) (fun _ _ => rfl) a nz

theorem quadraticInsertion_norm {m : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×(m+1)]→L[ℝ] E) :
    ‖quadraticInsertion N P‖≤(m+1:ℕ)*(‖P‖*‖N‖) := by
  classical
  unfold quadraticInsertion
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (m+1), ‖P‖*‖N‖ := Finset.sum_le_sum fun i _ => by
      simpa using insertFirst_norm N (P.domDomCongr (Equiv.swap 0 i))
    _ = _ := by simp
end
end Ericksen.Plane.CylinderModes
