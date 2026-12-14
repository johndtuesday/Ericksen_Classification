import AppendixJ.CurveFlat
import AppendixJ.CurveRate
import AppendixJ.CurveJacobi

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [CharZero K] [Algebra ℂ K] {D : CurveOrders K X}
variable {L : CurveLines D} {F : CurveFrame K} {p v : Fin 3 → K}

/-- The moving alternative of J.S2, conditional on a rational chart
of the proposed complete curve. The geometric inputs are isolated in
CurveOrders, CurveLines, MovingCharts, RegularSpatial, and CurveResidues.
Neither a rate nor a center nor the full flatness tensor is supplied. -/
theorem moving_curve_excluded (R : CurveResidues L F p v)
    (charts : MovingCharts L F v) (sp : RegularSpatial L F)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    (triple : ∀ k, jacobiCycle F 0 1 2 k = 0) {s u : ℂ} (hs : s ≠ 0) (hu : u ≠ 0) (dif : u ≠ 1)
    (first : CurveSix F (curveKoszul F ![1,1,1]))
    (second : CurveSix F (curveKoszul F ![s,1,u])) : False := by
  have jac := frame_jacobi_of_triple triple
  have ker := chart_kernel_basis charts kill
  have np : p ≠ 0 := by
    intro z
    have h := lift.scale
    simp [z] at h
  obtain ⟨μ,t⟩ := kernel_transport ker
  obtain ⟨C,eq,val⟩ := transport_degree_data R charts sp jac lift kill t
  subst L
  have h₁ : ∀ i, (![1,1,1] : Fin 3 → ℂ) i ≠ 0 := by intro i; fin_cases i <;> simp
  have h₂ : ∀ i, ![s,1,u] i ≠ 0 := by intro i; fin_cases i <;> simp [hs,hu]
  have g₁ := curve_koszul_skew F h₁
  have g₂ := curve_koszul_skew F h₂
  have c₁ := connection_of_six h₁ g₁ (curve_koszul_torsion F h₁) jac first
  have c₂ := connection_of_six h₂ g₂ (curve_koszul_torsion F h₂) jac second
  have m₁ := contract_connection c₁ kill lift t
  have m₂ := contract_connection c₂ kill lift t
  rw [val] at m₁ m₂
  refine no_contracted_curve C hs hu dif np ker.1 (chart_kernel_primitive charts)
    (chart_euler_lifts charts kill ker.1 lift) ?_ ?_
    (curve_koszul_regular sp _) (curve_koszul_regular sp _) m₁ m₂
  · have e : (fun n => algebraMap ℂ K ((![1,1,1] : Fin 3 → ℂ) n)) = ![1,1,1] := by
      funext n
      fin_cases n <;> simp
    exact e ▸ g₁
  · have e : (fun n => algebraMap ℂ K (![s,1,u] n)) =
        ![algebraMap ℂ K s,1,algebraMap ℂ K u] := by
      funext n
      fin_cases n <;> simp
    exact e ▸ g₂

end Ericksen.AppendixJ
