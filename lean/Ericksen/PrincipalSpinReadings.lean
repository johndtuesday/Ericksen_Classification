import Ericksen.PrincipalSimilarityLift
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Raised cyclic components of the connection along X, in the physical
frame, with constant inverse metric weights t. -/
def netSpinReading (t : V) (L : Fin 3 → V → ℝ) (X : V → V) (l : Fin 3) (y : V) :=
  t (l+1) * ∑ a,netSpeed L X a y *
    gamma (fun m=>(t m)⁻¹) (netBracketSlots (netBends L y)) a (l+1) (l+2)

/-- Contracting the raised Koszul coefficients with X expresses each
off-diagonal spin entry as a difference of two measured works. -/
theorem net_raised_spin_work {t : V} (nz : ∀ i,t i≠0) (L : Fin 3 → V → ℝ) (X : V → V)
    (y : V) {i j : Fin 3} (ne : i≠j) :
    t i * (∑ a,netSpeed L X a y * gamma (fun m=>(t m)⁻¹) (netBracketSlots (netBends L y)) a i j) =
    t i * netSimilarityWork L X i j y - t j * netSimilarityWork L X j i y := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (t i) (netSpeed L X _ y),net_raised_gamma_eq nz,netRaisedGamma,netLeg,mul_sub,Finset.sum_sub_distrib]
  simp [netSlope,net_log_offdiag L y ne,net_log_offdiag L y (Ne.symm ne),netSimilarityWork,ne,Ne.symm ne,mul_ite]
  ring

/-- Both formulas (S1) for the raised connection readings in (cyclic)
frame order. The second reading uses the inverse weights of the second
metric; the physical spin-covector convention uses product-one weights. -/
theorem net_spin_work_readings {t : V} (nz : ∀ i,t i≠0) (L : Fin 3 → V → ℝ)
    (X : V → V) (l : Fin 3) (y : V) :
    netSpinReading (fun _=>1) L X l y =
      netSimilarityWork L X (l+1) (l+2) y-netSimilarityWork L X (l+2) (l+1) y ∧
    netSpinReading t L X l y =
      t (l+1)*netSimilarityWork L X (l+1) (l+2) y-t (l+2)*netSimilarityWork L X (l+2) (l+1) y := by
  have ne : l+1≠l+2 := by fin_cases l <;> decide
  exact ⟨by simpa only [netSpinReading,one_mul] using net_raised_spin_work (t:=fun _=>1) (fun _=>one_ne_zero) L X y ne,
    net_raised_spin_work nz L X y ne⟩
end
end Ericksen.OneTwist
