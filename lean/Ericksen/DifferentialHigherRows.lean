import Ericksen.DifferentialJetRows

namespace Ericksen.Plane
set_option maxHeartbeats 700000
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable {d : V} {s : Fin 17 → A} {D : Fin 3 → Derivation ℝ A A}

/-- The algebra derivations reproduce the complete fifteen-coordinate lower field. -/
theorem differential_low_evolution (sp : Spectrum d) (h : DifferentialFrameJet d s D)
    (i : Fin 3) (j : Fin 15) : D i (s (into17 j))=aeval s (lowField d (geometricRhs d) i j) := by
  induction j using @Fin.addCases 9 6
  · rename_i k
    simpa only [lowField,Fin.append_left,aeval_rename,into15] using h.first i k
  · rename_i k
    simpa only [lowField,Fin.append_right,algebra_jet_idx,qIndex] using
      differential_second_evolution sp h (idx i k)

/-- Differentiating all 27 second equations and commuting the q derivatives
gives the 99 third equations of Appendix G inside the coefficient algebra. -/
theorem differential_third_rows (sp : Spectrum d) (h : DifferentialFrameJet d s D) :
    thirdRows (ratio d) (algebraJet D (algebraJet D (fun k=>s (into17 (qIndex k))))) =
      fun j=>aeval s (Kpoly d (geometricRhs d) j) := by
  let E:=algebraJet D (fun k=>s (into17 (qIndex k)))
  funext a
  induction a using @Fin.addCases 81 18
  · rename_i a
    obtain ⟨⟨i,j⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=27)).surjective a
    change thirdRows (ratio d) (algebraJet D E) (Fin.castAdd 18 (idx i j : Fin 81)) = aeval s (Kpoly d (geometricRhs d) (Fin.castAdd 18 (idx i j : Fin 81)))
    simp only [thirdRows,Kpoly,Fin.append_left,unpack_idx]
    change secondRows (ratio d) (fun k=>algebraJet D E (idx i k)) j =
      aeval s (Frame.push into17 (Rpoly d (geometricRhs d) j) (lowField d (geometricRhs d) i))
    simp only [algebra_jet_idx]
    rw [←derivative_jet_push (D i) into17 s _ _ (differential_low_evolution sp h i)]
    exact (linear_second_rows (D i).toLinearMap _ E j).symm.trans
      (congrArg (D i) (congrFun (differential_second_rows h) j))
  · rename_i a
    obtain ⟨⟨p,k⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=6)).surjective a
    change thirdRows (ratio d) (algebraJet D E) (Fin.natAdd 81 (idx p k : Fin 18)) = aeval s (Kpoly d (geometricRhs d) (Fin.natAdd 81 (idx p k : Fin 18)))
    simp only [thirdRows,Kpoly,Fin.append_right,unpack_idx]
    change algebraJet D E (idx (lo p) (idx (hi p) k : Fin 18)) -
        algebraJet D E (idx (hi p) (idx (lo p) k : Fin 18)) =
      aeval s (∑ m : Fin 3,X (into17 (into15 (idx p m : Fin 9))) * Epoly d (geometricRhs d) (idx m k))
    simp only [E,algebra_jet_idx,h.bracket,map_sum,map_mul,aeval_X]
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (s (into17 (into15 (idx p m))) * ·) (by
      simpa only [algebra_jet_idx] using differential_second_evolution sp h (idx m k))

/-- The full seventeen-coordinate circuit now agrees with the algebra
derivations, including the two derivatives selected from the third solve. -/
theorem differential_frame_evolution (sp : Spectrum d) (h : DifferentialFrameJet d s D)
    (i : Fin 3) (k : Fin 17) : D i (s k)=aeval s (circuit d (geometricRhs d) i k) := by
  induction k using @Fin.addCases 15 2
  · rename_i j
    simpa only [circuit,Fin.append_left,into17] using differential_low_evolution sp h i j
  · rename_i j
    obtain ⟨nr,ng⟩:=ratio_units sp
    let E:=algebraJet D (fun k=>s (into17 (qIndex k)))
    have eq:=congrFun (module_third_recovery _ nr ng (algebraJet D E)) (idx i (tSlot j))
    rw [show thirdRows (ratio d) (algebraJet D E)=_ from differential_third_rows sp h] at eq
    simp only [circuit,Fin.append_right]
    change D i (s (tIndex j))=aeval s (thirdSolve (ratio d) (Kpoly d (geometricRhs d)) (idx i (tSlot j)))
    rw [h.tau]
    simpa only [thirdSolve,fibre_eval_row,algebra_jet_idx,E] using eq.symm

/-- Every third-stage residual, including every unselected row, vanishes as
an actual value in the differential algebra. -/
theorem differential_third_debt (sp : Spectrum d) (h : DifferentialFrameJet d s D) (j : Fin 99) :
    aeval s (thirdDebt d (geometricRhs d) j)=0 := by
  let E:=algebraJet D (fun k=>s (into17 (qIndex k)))
  let W:=algebraJet D E
  have rows : thirdRows (ratio d) W = _ := differential_third_rows sp h
  obtain ⟨nr,ng⟩:=ratio_units sp
  have unique:=module_third_recovery _ nr ng W
  rw [rows] at unique
  simp only [thirdDebt,map_sub,sub_eq_zero]
  apply Eq.trans _ (linear_third_rows (aeval s : Poly 17 →ₐ[ℝ] A).toLinearMap _ _ j).symm
  have equiv : (fun k=>aeval s (thirdSolve (ratio d) (Kpoly d (geometricRhs d)) k)) = W := by
    simpa only [thirdSolve,fibre_eval_row] using unique
  change aeval s (Kpoly d (geometricRhs d) j)=thirdRows (ratio d) (fun k=>aeval s (thirdSolve _ _ k)) j
  rw [equiv]
  exact (congrFun rows j).symm

end
end Ericksen.Plane
