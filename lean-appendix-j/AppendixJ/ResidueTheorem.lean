import AppendixJ.GlobalCancellation

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim)
  (δ : Derivation ℂ K K) (norm : δ (G.φ (X (F.T.s i))) = 1)
  (dim : G.CurveCharts)
  (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
    ∃ c : ℂ, algebraMap ℂ K c = a)

include norm dim constant in
/-- Every rational differential in the global basis has finite residue
support and the sum on a containing set is zero. -/
theorem chartResidue_sum (a : K) :
    ∃ S : Finset (ProjectiveReading Z), (∀ y ∉ S, chartResidue F gen one i δ y a = 0) ∧
      ∑ y ∈ S, chartResidue F gen one i δ y a = 0 := by
  let U := chartCoordinate F gen one i
  let f := G.φ (X (F.T.s i))
  have eq (y) : (U y).compression.symbol a f = chartResidue F gen one i δ y a := by
    rw [(U y).trace_residue δ (chart_speed_ne_zero F gen one i δ y norm)
      (chart_chain_rule F gen one i δ y),show δ f = 1 from norm,mul_one]
    rfl
  simp_rw [← eq]
  exact global_cancellation U (G.finite_poles gen dim) (G.approximate U) constant a f

theorem sum_support_independent {Y : Type} (f : Y → ℂ) (S T : Finset Y)
    (hs : ∀ y ∉ S, f y = 0) (ht : ∀ y ∉ T, f y = 0) :
    ∑ y ∈ S, f y = ∑ y ∈ T, f y := by
  classical
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := T)) (fun y _ => hs y)).trans
    (Finset.sum_subset Finset.subset_union_right (fun y _ => ht y)).symm

/-- Construction of all four residue laws on the projective curve. -/
noncomputable def projectiveResidues (norm : δ (G.φ (X (F.T.s i))) = 1)
    (dim : G.CurveCharts)
    (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
      ∃ c : ℂ, algebraMap ℂ K c = a) : ProjectiveResidues F i δ where
  res := chartResidue F gen one i δ
  regular y := chartResidue_regular F gen one i δ y norm
  simple y := chartResidue_simple F gen one i δ y norm
  finite a := by
    obtain ⟨S,h,_⟩ := chartResidue_sum F gen one i δ norm dim constant a
    exact ⟨S,h⟩
  total a S h := by
    obtain ⟨T,k,s⟩ := chartResidue_sum F gen one i δ norm dim constant a
    exact (sum_support_independent _ S T h k).trans s

end Ericksen.AppendixJ
